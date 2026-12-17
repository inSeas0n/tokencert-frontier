/-
  EmitGoldenVectors.lean
  Executable Pure-Init Lean 4.37.0 golden-vector emitter for 4-way semantic fidelity:
    Lean 4.37.0 <-> Compiled C++20/AVX-512F DLL <-> Pure-Python Mirror <-> Live BPE Fuzzer & Grammar-Tree Sampler.
  Writes deterministic LF-normalized `artifacts/golden_vectors.json` + `artifacts/golden_vectors.sha256`
  using a self-contained Pure-Lean SHA-256 implementation (zero external dependencies).
-/
import TokenCert

open TokenCert

namespace GoldenEmitter

/-! ### Self-Contained Pure-Lean FIPS 180-4 SHA-256 -/

private def sha256K : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
]

private def rotr32 (x : UInt32) (n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

private def padSha256 (msg : ByteArray) : ByteArray := Id.run do
  let bitLen : UInt64 := (UInt64.ofNat msg.size) * 8
  let mut out := msg.push 0x80
  while out.size % 64 != 56 do
    out := out.push 0x00
  for i in [0:8] do
    let shift : UInt64 := UInt64.ofNat ((7 - i) * 8)
    out := out.push (UInt8.ofNat ((bitLen >>> shift) &&& 0xff).toNat)
  return out

private def readBE32 (bs : ByteArray) (off : Nat) : UInt32 :=
  let b0 := (bs.get! off).toUInt32
  let b1 := (bs.get! (off + 1)).toUInt32
  let b2 := (bs.get! (off + 2)).toUInt32
  let b3 := (bs.get! (off + 3)).toUInt32
  (b0 <<< 24) ||| (b1 <<< 16) ||| (b2 <<< 8) ||| b3

private def hexChar (n : UInt32) : Char :=
  let v := n.toNat
  if v < 10 then Char.ofNat (48 + v) else Char.ofNat (87 + v)

private def u32ToHex (x : UInt32) : String := Id.run do
  let mut s := ""
  for i in [0:8] do
    let shift : UInt32 := UInt32.ofNat ((7 - i) * 4)
    s := s.push (hexChar ((x >>> shift) &&& 0xf))
  return s

def sha256Hex (msg : ByteArray) : String := Id.run do
  let padded := padSha256 msg
  let mut h0 : UInt32 := 0x6a09e667
  let mut h1 : UInt32 := 0xbb67ae85
  let mut h2 : UInt32 := 0x3c6ef372
  let mut h3 : UInt32 := 0xa54ff53a
  let mut h4 : UInt32 := 0x510e527f
  let mut h5 : UInt32 := 0x9b05688c
  let mut h6 : UInt32 := 0x1f83d9ab
  let mut h7 : UInt32 := 0x5be0cd19
  let numBlocks := padded.size / 64
  for blk in [0:numBlocks] do
    let base := blk * 64
    let mut w : Array UInt32 := Array.replicate 64 0
    for i in [0:16] do
      w := w.set! i (readBE32 padded (base + i * 4))
    for i in [16:64] do
      let w15 := w[i - 15]!
      let w2 := w[i - 2]!
      let s0 := (rotr32 w15 7) ^^^ (rotr32 w15 18) ^^^ (w15 >>> 3)
      let s1 := (rotr32 w2 17) ^^^ (rotr32 w2 19) ^^^ (w2 >>> 10)
      w := w.set! i (w[i - 16]! + s0 + w[i - 7]! + s1)
    let mut a := h0
    let mut b := h1
    let mut c := h2
    let mut d := h3
    let mut e := h4
    let mut f := h5
    let mut g := h6
    let mut h := h7
    for i in [0:64] do
      let s1 := (rotr32 e 6) ^^^ (rotr32 e 11) ^^^ (rotr32 e 25)
      let ch := (e &&& f) ^^^ ((~~~e) &&& g)
      let t1 := h + s1 + ch + sha256K[i]! + w[i]!
      let s0 := (rotr32 a 2) ^^^ (rotr32 a 13) ^^^ (rotr32 a 22)
      let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
      let t2 := s0 + maj
      h := g
      g := f
      f := e
      e := d + t1
      d := c
      c := b
      b := a
      a := t1 + t2
    h0 := h0 + a
    h1 := h1 + b
    h2 := h2 + c
    h3 := h3 + d
    h4 := h4 + e
    h5 := h5 + f
    h6 := h6 + g
    h7 := h7 + h
  return u32ToHex h0 ++ u32ToHex h1 ++ u32ToHex h2 ++ u32ToHex h3 ++
         u32ToHex h4 ++ u32ToHex h5 ++ u32ToHex h6 ++ u32ToHex h7

/-! ### Minimal Deterministic JSON Serializers -/

private def jsonBool (b : Bool) : String := if b then "true" else "false"

private def jsonStr (s : String) : String :=
  "\"" ++ s ++ "\""

private def jsonNatList (xs : List Nat) : String :=
  "[" ++ String.intercalate ", " (xs.map toString) ++ "]"

private def jsonTokList (ts : List Tok) : String :=
  "[" ++ String.intercalate ", " (ts.map jsonNatList) ++ "]"

private def jsonRule (r : MergeRule) : String :=
  "{\"left\": " ++ jsonNatList r.left ++ ", \"right\": " ++ jsonNatList r.right ++ "}"

private def jsonDict (d : BPEDict) : String :=
  "[" ++ String.intercalate ", " (d.map jsonRule) ++ "]"

private def jsonEdge (e : ProductEdge) : String :=
  "[" ++ toString e.src ++ ", " ++ toString e.dst ++ "]"

private def jsonPA (pa : ProductAutomaton) : String :=
  "{\"num_states\": " ++ toString pa.numStates ++
  ", \"edges\": [" ++ String.intercalate ", " (pa.edges.map jsonEdge) ++ "]}"

private def jsonRat (q : RatPair) : String :=
  "[" ++ toString q.num ++ ", " ++ toString q.den ++ "]"

private def jsonGuard (g : GuardInterval) : String :=
  "[" ++ toString g.lo ++ ", " ++ toString g.hi ++ "]"

private def jsonRadiusMode : RadiusCertMode → String
  | .finiteDAG rL rR wA wB pa ranks =>
      "{\"kind\": \"finite_dag\", \"r_l\": " ++ toString rL ++
      ", \"r_r\": " ++ toString rR ++
      ", \"window_a\": " ++ toString wA ++
      ", \"window_b\": " ++ toString wB ++
      ", \"pa\": " ++ jsonPA pa ++
      ", \"ranks\": " ++ jsonNatList ranks ++ "}"
  | .infiniteSelfPair selfTok =>
      "{\"kind\": \"infinite_self_pair\", \"self_tok\": " ++ jsonNatList selfTok ++ "}"
  | .infiniteCycle pa cw =>
      "{\"kind\": \"infinite_cycle\", \"pa\": " ++ jsonPA pa ++
      ", \"cycle_states\": " ++ jsonNatList cw.states ++ "}"

private def jsonTokenCert (name : String) (cert : TokenCert) : String :=
  let verdict := checkTokenCert cert
  let encodedJoin := bpeEncode cert.dict (cert.spliceLeft ++ cert.spliceRight)
  let encodedSplit := bpeEncode cert.dict cert.spliceLeft ++ bpeEncode cert.dict cert.spliceRight
  "    {\n" ++
  "      \"id\": " ++ jsonStr name ++ ",\n" ++
  "      \"dict\": " ++ jsonDict cert.dict ++ ",\n" ++
  "      \"radius_mode\": " ++ jsonRadiusMode cert.radiusMode ++ ",\n" ++
  "      \"splice_left\": " ++ jsonNatList cert.spliceLeft ++ ",\n" ++
  "      \"splice_right\": " ++ jsonNatList cert.spliceRight ++ ",\n" ++
  "      \"cd_cert\": {\"ground_truth_in_c\": " ++ jsonBool cert.cdCert.groundTruthInC ++
    ", \"p_star\": " ++ jsonRat cert.cdCert.pStar ++
    ", \"step_masses\": [" ++ String.intercalate ", " (cert.cdCert.stepMasses.map jsonRat) ++ "]},\n" ++
  "      \"gad_cert\": {\"branch_a_valid\": " ++ jsonRat cert.gadCert.branchAValid ++
    ", \"branch_b_valid\": " ++ jsonRat cert.gadCert.branchBValid ++
    ", \"claimed_branch_a\": " ++ jsonRat cert.gadCert.claimedBranchA ++ "},\n" ++
  "      \"sym_cert\": {\"guards\": [" ++ String.intercalate ", " (cert.symCert.guards.map jsonGuard) ++ "]" ++
    ", \"claimed_total\": " ++ toString cert.symCert.claimedTotal ++
    ", \"fpras_est\": " ++ toString cert.symCert.fprasEst ++
    ", \"eps_num\": " ++ toString cert.symCert.epsNum ++
    ", \"eps_den\": " ++ toString cert.symCert.epsDen ++ "},\n" ++
  "      \"dred\": {\"entry_epoch\": " ++ toString cert.dredEntryEpoch ++
    ", \"live_epoch\": " ++ toString cert.dredLiveEpoch ++
    ", \"deps\": " ++ jsonNatList cert.dredDeps ++
    ", \"dirty\": " ++ jsonNatList cert.dredDirty ++ "},\n" ++
  "      \"expected\": {\n" ++
  "        \"check_token_cert\": " ++ jsonBool verdict ++ ",\n" ++
  "        \"check_radius_mode\": " ++ jsonBool (checkRadiusMode cert.dict cert.radiusMode) ++ ",\n" ++
  "        \"is_certified_cut\": " ++ jsonBool (isCertifiedCut cert.dict cert.spliceLeft cert.spliceRight) ++ ",\n" ++
  "        \"check_non_degradation\": " ++ jsonBool (checkNonDegradation cert.cdCert) ++ ",\n" ++
  "        \"check_gad\": " ++ jsonBool (checkGADCert cert.gadCert) ++ ",\n" ++
  "        \"check_sym_guard\": " ++ jsonBool (checkSymGuardCert cert.symCert) ++ ",\n" ++
  "        \"check_dred_reuse\": " ++ jsonBool (checkDRedReuse cert.dredEntryEpoch cert.dredLiveEpoch cert.dredDeps cert.dredDirty) ++ ",\n" ++
  "        \"has_self_pair\": " ++ jsonBool (hasSelfPairRule cert.dict) ++ ",\n" ++
  "        \"encoded_join\": " ++ jsonTokList encodedJoin ++ ",\n" ++
  "        \"encoded_split\": " ++ jsonTokList encodedSplit ++ ",\n" ++
  "        \"splice_equal\": " ++ jsonBool (encodedJoin == encodedSplit) ++ "\n" ++
  "      }\n" ++
  "    }"

/-! ### Golden Vector Cases (Positive + Adversarial Negative Controls) -/

private def bpeVector (vid : String) (dict : BPEDict) (x y : List Sym) : String :=
  let encX := bpeEncode dict x
  let encY := bpeEncode dict y
  let encXY := bpeEncode dict (x ++ y)
  let cutOk := isCertifiedCut dict x y
  let boundsXY := internalBoundaries encXY
  "    {\n" ++
  "      \"id\": " ++ jsonStr vid ++ ",\n" ++
  "      \"dict\": " ++ jsonDict dict ++ ",\n" ++
  "      \"x\": " ++ jsonNatList x ++ ",\n" ++
  "      \"y\": " ++ jsonNatList y ++ ",\n" ++
  "      \"expected\": {\n" ++
  "        \"has_self_pair\": " ++ jsonBool (hasSelfPairRule dict) ++ ",\n" ++
  "        \"enc_x\": " ++ jsonTokList encX ++ ",\n" ++
  "        \"enc_y\": " ++ jsonTokList encY ++ ",\n" ++
  "        \"enc_xy\": " ++ jsonTokList encXY ++ ",\n" ++
  "        \"boundaries_xy\": " ++ jsonNatList boundsXY ++ ",\n" ++
  "        \"is_certified_cut\": " ++ jsonBool cutOk ++ ",\n" ++
  "        \"splice_equal\": " ++ jsonBool (encXY == encX ++ encY) ++ "\n" ++
  "      }\n" ++
  "    }"

private def selfPairRippleVector (vid : String) (sym : Sym) (k : Nat) : String :=
  let plain := plainEvenBoundaries sym k
  let shifted := shiftedPrependedBoundaries sym k
  let disjoint := plain.all (fun b => !shifted.contains b)
  "    {\n" ++
  "      \"id\": " ++ jsonStr vid ++ ",\n" ++
  "      \"sym\": " ++ toString sym ++ ",\n" ++
  "      \"k\": " ++ toString k ++ ",\n" ++
  "      \"expected\": {\n" ++
  "        \"plain_even_boundaries\": " ++ jsonNatList plain ++ ",\n" ++
  "        \"shifted_prepended_boundaries\": " ++ jsonNatList shifted ++ ",\n" ++
  "        \"disjoint\": " ++ jsonBool disjoint ++ "\n" ++
  "      }\n" ++
  "    }"

private def dagVector (vid : String) (pa : ProductAutomaton) (ranks : List Nat) (radius : Nat) : String :=
  let ok := checkProductDAGRank pa ranks radius
  "    {\n" ++
  "      \"id\": " ++ jsonStr vid ++ ",\n" ++
  "      \"pa\": " ++ jsonPA pa ++ ",\n" ++
  "      \"ranks\": " ++ jsonNatList ranks ++ ",\n" ++
  "      \"radius\": " ++ toString radius ++ ",\n" ++
  "      \"expected_valid\": " ++ jsonBool ok ++ "\n" ++
  "    }"

private def allTokenCertCases : List (String × TokenCert) :=
  let base := finiteRadiusCertWitness
  [ ("cert_finite_dag_witness", finiteRadiusCertWitness)
  , ("cert_infinite_selfpair_witness", infiniteSelfPairCertWitness)
  , ("cert_infinite_cycle_witness", infiniteCycleCertWitness)
  , ("cert_rej_atk01_selfpair_claimed_finite",
      { base with dict := [⟨[97], [97]⟩] })
  , ("cert_rej_atk02_cycle_claimed_finite",
      { base with radiusMode := .finiteDAG 2 1 0 4 ⟨2, [⟨0, 1⟩, ⟨1, 0⟩]⟩ [0, 1] })
  , ("cert_rej_atk03_forged_dag_rank",
      { base with radiusMode := .finiteDAG 2 1 0 4 ⟨3, [⟨0, 1⟩, ⟨1, 2⟩]⟩ [0, 2, 1] })
  , ("cert_rej_atk04_underwidth_window",
      { base with radiusMode := .finiteDAG 2 1 0 3 ⟨3, [⟨0, 1⟩, ⟨1, 2⟩]⟩ [0, 1, 2] })
  , ("cert_rej_atk05_uncertified_splice",
      { base with spliceLeft := [97], spliceRight := [98] })
  , ("cert_rej_atk07_deadend_zero_mass",
      { base with cdCert := ⟨true, ⟨1, 4⟩, [⟨1, 2⟩, ⟨0, 1⟩]⟩ })
  , ("cert_rej_atk08_local_mask_3x_bias",
      { base with gadCert := ⟨⟨1, 10⟩, ⟨5, 10⟩, ⟨1, 2⟩⟩ })
  , ("cert_rej_atk09_excluded_ground_truth",
      { base with cdCert := ⟨false, ⟨1, 4⟩, [⟨3, 4⟩]⟩ })
  , ("cert_rej_atk10_overlapping_sym_guards",
      { base with symCert := ⟨[⟨0, 9⟩, ⟨6, 15⟩], 20, 20, 1, 10⟩ })
  , ("cert_rej_atk11_stale_dred_mask",
      { base with dredEntryEpoch := 4, dredLiveEpoch := 5, dredDeps := [1, 7], dredDirty := [7, 9] })
  ]

private def allBPECases : List String :=
  [ bpeVector "bpe_ab_certified_barrier" [⟨[97], [98]⟩] [97, 98, 10] [97, 98]
  , bpeVector "bpe_ab_uncertified_bug3" [⟨[97], [98]⟩] [97] [98]
  , bpeVector "bpe_multistage_priority"
      [⟨[97], [98]⟩, ⟨[98], [99]⟩, ⟨[97, 98], [99]⟩]
      [97, 98, 99, 10] [97, 98, 99]
  , bpeVector "bpe_multistage_uncertified_cross"
      [⟨[97], [98]⟩, ⟨[97, 98], [99]⟩]
      [97, 98] [99]
  , bpeVector "bpe_selfpair_space_cl100k_prefix"
      [⟨[32], [32]⟩]
      [32, 32, 32, 32] [32, 32]
  , bpeVector "bpe_selfpair_space_odd_uncertified"
      [⟨[32], [32]⟩]
      [32, 32, 32] [32, 32]
  , bpeVector "bpe_gpt2_style_chain_then_selfpair"
      [⟨[105], [110]⟩, ⟨[116], [104]⟩, ⟨[32], [32]⟩]
      [105, 110, 10] [116, 104, 32, 32]
  , bpeVector "bpe_empty_left" [⟨[97], [98]⟩] [] [97, 98]
  ]

private def allSelfPairCases : List String :=
  [ selfPairRippleVector "selfpair_a_k2" 97 2
  , selfPairRippleVector "selfpair_a_k8" 97 8
  , selfPairRippleVector "selfpair_space_k16" 32 16
  ]

private def allDAGCases : List String :=
  [ dagVector "dag_chain_valid_r2" ⟨3, [⟨0, 1⟩, ⟨1, 2⟩]⟩ [0, 1, 2] 2
  , dagVector "dag_diamond_valid_r3" ⟨4, [⟨0, 1⟩, ⟨0, 2⟩, ⟨1, 3⟩, ⟨2, 3⟩]⟩ [0, 1, 2, 3] 3
  , dagVector "dag_20node_avx512_tail_valid"
      ⟨20, (List.range 19).map (fun i => ⟨i, i + 1⟩)⟩
      (List.range 20) 19
  , dagVector "dag_cycle_2node_rejected" ⟨2, [⟨0, 1⟩, ⟨1, 0⟩]⟩ [0, 1] 2
  , dagVector "dag_forged_equal_rank_rejected" ⟨3, [⟨0, 1⟩, ⟨1, 2⟩]⟩ [0, 1, 1] 2
  , dagVector "dag_exceeds_radius_rejected" ⟨3, [⟨0, 1⟩, ⟨1, 2⟩]⟩ [0, 1, 3] 2
  , dagVector "dag_oob_dst_rejected" ⟨2, [⟨0, 2⟩]⟩ [0, 1] 2
  ]

private def sha256TestVectors : List (String × String) :=
  [ ("", sha256Hex "".toUTF8)
  , ("abc", sha256Hex "abc".toUTF8)
  , ("tokencert-v1.0.0", sha256Hex "tokencert-v1.0.0".toUTF8)
  ]

def buildGoldenJson : String :=
  let certEntries := allTokenCertCases.map (fun (n, c) => jsonTokenCert n c)
  let shaEntries := sha256TestVectors.map (fun (inp, dig) =>
    "    {\"input\": " ++ jsonStr inp ++ ", \"sha256\": " ++ jsonStr dig ++ "}")
  "{\n" ++
  "  \"schema_version\": \"tokencert-golden-v1.0.0\",\n" ++
  "  \"lean_version\": \"4.37.0\",\n" ++
  "  \"bpe_vectors\": [\n" ++ String.intercalate ",\n" allBPECases ++ "\n  ],\n" ++
  "  \"selfpair_ripple_vectors\": [\n" ++ String.intercalate ",\n" allSelfPairCases ++ "\n  ],\n" ++
  "  \"product_dag_vectors\": [\n" ++ String.intercalate ",\n" allDAGCases ++ "\n  ],\n" ++
  "  \"token_cert_vectors\": [\n" ++ String.intercalate ",\n" certEntries ++ "\n  ],\n" ++
  "  \"sha256_vectors\": [\n" ++ String.intercalate ",\n" shaEntries ++ "\n  ]\n" ++
  "}\n"

end GoldenEmitter

def main (args : List String) : IO Unit := do
  let outPath : System.FilePath ←
    match args with
    | p :: _ => pure ⟨p⟩
    | [] =>
        if (← System.FilePath.pathExists ⟨"lean-toolchain"⟩) then
          pure ⟨"../artifacts/golden_vectors.json"⟩
        else
          pure ⟨"artifacts/golden_vectors.json"⟩
  let shaPath : System.FilePath := ⟨outPath.toString.replace ".json" ".sha256"⟩
  if let some parent := outPath.parent then
    IO.FS.createDirAll parent
  let content := GoldenEmitter.buildGoldenJson
  IO.FS.writeFile outPath content
  let digest := GoldenEmitter.sha256Hex content.toUTF8
  IO.FS.writeFile shaPath (digest ++ "  golden_vectors.json\n")
  IO.println s!"Emitted {outPath} ({content.toUTF8.size} bytes, sha256={digest})"
