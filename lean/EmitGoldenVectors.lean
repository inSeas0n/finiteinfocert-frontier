import FiniteInfoCert

open FiniteInfoCert
open FiniteInfoCert.MetaVLF
open FiniteInfoCert.ORBGRAND
open FiniteInfoCert.EdgeworthQ
open FiniteInfoCert.VURCMAC
open FiniteInfoCert.TensorRM
open FiniteInfoCert.GoldenVectors

/-! ### Pure-Lean FIPS 180-4 SHA-256 (0 external deps, LF-only golden vector receipt) -/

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

private def rotr32 (x n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

private def hexDigit (n : UInt32) : Char :=
  let v := (n &&& 0xF).toNat
  if v < 10 then Char.ofNat ('0'.toNat + v)
  else Char.ofNat ('a'.toNat + (v - 10))

private def u32ToHex (x : UInt32) : String :=
  String.ofList [
    hexDigit (x >>> 28), hexDigit (x >>> 24), hexDigit (x >>> 20), hexDigit (x >>> 16),
    hexDigit (x >>> 12), hexDigit (x >>> 8),  hexDigit (x >>> 4),  hexDigit x
  ]

private def sha256Hex (bytes : ByteArray) : String := Id.run do
  let bitLen : UInt64 := (bytes.size.toUInt64) * 8
  let mut buf := bytes.push 0x80
  while buf.size % 64 != 56 do
    buf := buf.push 0x00
  for shift in [56, 48, 40, 32, 24, 16, 8, 0] do
    buf := buf.push ((bitLen >>> shift.toUInt64).toUInt8)
  let mut h0 : UInt32 := 0x6a09e667
  let mut h1 : UInt32 := 0xbb67ae85
  let mut h2 : UInt32 := 0x3c6ef372
  let mut h3 : UInt32 := 0xa54ff53a
  let mut h4 : UInt32 := 0x510e527f
  let mut h5 : UInt32 := 0x9b05688c
  let mut h6 : UInt32 := 0x1f83d9ab
  let mut h7 : UInt32 := 0x5be0cd19
  let numBlocks := buf.size / 64
  for blk in [0:numBlocks] do
    let base := blk * 64
    let mut w : Array UInt32 := Array.replicate 64 0
    for i in [0:16] do
      let b0 := (buf.get! (base + 4 * i)).toUInt32
      let b1 := (buf.get! (base + 4 * i + 1)).toUInt32
      let b2 := (buf.get! (base + 4 * i + 2)).toUInt32
      let b3 := (buf.get! (base + 4 * i + 3)).toUInt32
      w := w.set! i ((b0 <<< 24) ||| (b1 <<< 16) ||| (b2 <<< 8) ||| b3)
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
    let mut hh := h7
    for i in [0:64] do
      let S1 := (rotr32 e 6) ^^^ (rotr32 e 11) ^^^ (rotr32 e 25)
      let ch := (e &&& f) ^^^ ((~~~e) &&& g)
      let temp1 := hh + S1 + ch + sha256K[i]! + w[i]!
      let S0 := (rotr32 a 2) ^^^ (rotr32 a 13) ^^^ (rotr32 a 22)
      let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
      let temp2 := S0 + maj
      hh := g
      g := f
      f := e
      e := d + temp1
      d := c
      c := b
      b := a
      a := temp1 + temp2
    h0 := h0 + a
    h1 := h1 + b
    h2 := h2 + c
    h3 := h3 + d
    h4 := h4 + e
    h5 := h5 + f
    h6 := h6 + g
    h7 := h7 + hh
  u32ToHex h0 ++ u32ToHex h1 ++ u32ToHex h2 ++ u32ToHex h3 ++
  u32ToHex h4 ++ u32ToHex h5 ++ u32ToHex h6 ++ u32ToHex h7

/-! ### Minimal Deterministic JSON Helpers -/

private def jStr (s : String) : String := "\"" ++ s ++ "\""
private def jBool (b : Bool) : String := if b then "true" else "false"
private def jArr (xs : List String) : String := "[" ++ String.intercalate ", " xs ++ "]"
private def jRat (r : RatQ) : String :=
  let (n, d) := reduceRatQ r
  "{\"num\": " ++ toString n ++ ", \"den\": " ++ toString d ++ "}"
private def jRatList (xs : List RatQ) : String := jArr (xs.map jRat)
private def jNatList (xs : List Nat) : String := jArr (xs.map toString)
private def jPairList (xs : List (Int × Nat)) : String :=
  jArr (xs.map (fun p => "[" ++ toString p.1 ++ ", " ++ toString p.2 ++ "]"))

private def emitMetaVLF (v : MetaVLFVector) : String :=
  let c := v.cert
  let ok := verifyMetaVLF c
  let bDual := betaDual c.gamma (RatQ.sub RatQ.one c.eps) c.P c.Q
  let mBeta := RatQ.mul (RatQ.ofNat c.M) bDual
  let lH : RatQ := if hM : c.M ≥ 2 then huffmanLen c.M c.kM hM else RatQ.zero
  let nOpt : RatQ :=
    if hM : c.M ≥ 2 then
      if hd : RatQ.lt c.delta RatQ.one then becVlfOptimalTime c.M c.kM hM c.eps c.delta hd
      else RatQ.zero
    else RatQ.zero
  let nUnclamped : RatQ :=
    if hM : c.M ≥ 2 then
      if hd : RatQ.lt c.delta RatQ.one then becVlfUnclamped c.M c.kM hM c.eps c.delta hd
      else RatQ.zero
    else RatQ.zero
  let coeff : RatQ :=
    if hC1 : c.C1.num > 0 then RatQ.neg (RatQ.divPos c.C c.C1 hC1) else RatQ.zero
  "    {\n" ++
  "      \"id\": " ++ jStr v.id ++ ",\n" ++
  "      \"pillar\": \"FI1\",\n" ++
  "      \"law\": " ++ jStr v.law ++ ",\n" ++
  "      \"expected_accepted\": " ++ jBool v.expected ++ ",\n" ++
  "      \"lean_accepted\": " ++ jBool ok ++ ",\n" ++
  "      \"inputs\": {\n" ++
  "        \"P\": " ++ jRatList c.P ++ ",\n" ++
  "        \"Q\": " ++ jRatList c.Q ++ ",\n" ++
  "        \"M\": " ++ toString c.M ++ ",\n" ++
  "        \"kM\": " ++ toString c.kM ++ ",\n" ++
  "        \"eps\": " ++ jRat c.eps ++ ",\n" ++
  "        \"delta\": " ++ jRat c.delta ++ ",\n" ++
  "        \"gamma\": " ++ jRat c.gamma ++ ",\n" ++
  "        \"C\": " ++ jRat c.C ++ ",\n" ++
  "        \"C1\": " ++ jRat c.C1 ++ "\n" ++
  "      },\n" ++
  "      \"outputs\": {\n" ++
  "        \"beta_dual\": " ++ jRat bDual ++ ",\n" ++
  "        \"m_times_beta_dual\": " ++ jRat mBeta ++ ",\n" ++
  "        \"huffman_len\": " ++ jRat lH ++ ",\n" ++
  "        \"vlf_optimal_time\": " ++ jRat nOpt ++ ",\n" ++
  "        \"vlf_unclamped_time\": " ++ jRat nUnclamped ++ ",\n" ++
  "        \"vlf_second_order_coeff\": " ++ jRat coeff ++ "\n" ++
  "      }\n" ++
  "    }"

private def emitORBGRAND (v : ORBGRANDVector) : String :=
  let c := v.cert
  let ok := verifyORBGRAND c
  let dVal : RatQ := if hn : c.pairs.length ≥ 2 then metricD c.pairs hn else RatQ.zero
  let dgVal : RatQ := if hn : c.pairs.length ≥ 2 then diagTerm c.pairs hn else RatQ.zero
  let uVal : RatQ := if hn : c.pairs.length ≥ 2 then uStat c.pairs hn else RatQ.zero
  let rcuVal : RatQ := orbRcuTerm c.M c.pComp
  let muVal : RatQ := if hm : c.u.length > 0 then metricExpectation c.u c.p hm else RatQ.zero
  "    {\n" ++
  "      \"id\": " ++ jStr v.id ++ ",\n" ++
  "      \"pillar\": \"FI2\",\n" ++
  "      \"law\": " ++ jStr v.law ++ ",\n" ++
  "      \"expected_accepted\": " ++ jBool v.expected ++ ",\n" ++
  "      \"lean_accepted\": " ++ jBool ok ++ ",\n" ++
  "      \"inputs\": {\n" ++
  "        \"pairs\": " ++ jPairList c.pairs ++ ",\n" ++
  "        \"M\": " ++ toString c.M ++ ",\n" ++
  "        \"p_comp\": " ++ jRat c.pComp ++ ",\n" ++
  "        \"u\": " ++ jRatList c.u ++ ",\n" ++
  "        \"p\": " ++ jRatList c.p ++ "\n" ++
  "      },\n" ++
  "      \"outputs\": {\n" ++
  "        \"metric_d\": " ++ jRat dVal ++ ",\n" ++
  "        \"diag_term\": " ++ jRat dgVal ++ ",\n" ++
  "        \"u_stat\": " ++ jRat uVal ++ ",\n" ++
  "        \"orb_rcu\": " ++ jRat rcuVal ++ ",\n" ++
  "        \"metric_mu\": " ++ jRat muVal ++ "\n" ++
  "      }\n" ++
  "    }"

private def emitEdgeworthQ (v : EdgeworthQVector) : String :=
  let c := v.cert
  let ok := verifyEdgeworthQ c
  let qs : RatQ := qShift c.alpha c.V c.z
  let cfs : RatQ := if hV : RatQ.lt RatQ.zero c.V then cfSkewShift c.T c.V c.z hV else RatQ.zero
  let e3 : RatQ := edgeworthE3 c.z c.c
  let qw : RatQ :=
    if hn : c.n > 0 then RatQ.mul c.phi (qDeformedWeight (dynamicDelta c.n hn c.alpha) c.u)
    else RatQ.zero
  "    {\n" ++
  "      \"id\": " ++ jStr v.id ++ ",\n" ++
  "      \"pillar\": \"FI3\",\n" ++
  "      \"law\": " ++ jStr v.law ++ ",\n" ++
  "      \"expected_accepted\": " ++ jBool v.expected ++ ",\n" ++
  "      \"lean_accepted\": " ++ jBool ok ++ ",\n" ++
  "      \"inputs\": {\n" ++
  "        \"n\": " ++ toString c.n ++ ",\n" ++
  "        \"V\": " ++ jRat c.V ++ ",\n" ++
  "        \"T\": " ++ jRat c.T ++ ",\n" ++
  "        \"alpha\": " ++ jRat c.alpha ++ ",\n" ++
  "        \"z\": " ++ jRat c.z ++ ",\n" ++
  "        \"c\": " ++ jRat c.c ++ ",\n" ++
  "        \"phi\": " ++ jRat c.phi ++ ",\n" ++
  "        \"u\": " ++ jRat c.u ++ "\n" ++
  "      },\n" ++
  "      \"outputs\": {\n" ++
  "        \"q_shift\": " ++ jRat qs ++ ",\n" ++
  "        \"cf_skew_shift\": " ++ jRat cfs ++ ",\n" ++
  "        \"edgeworth_e3\": " ++ jRat e3 ++ ",\n" ++
  "        \"q_weighted_density\": " ++ jRat qw ++ "\n" ++
  "      }\n" ++
  "    }"

private def emitVURCMAC (v : VURCMACVector) : String :=
  let c := v.cert
  let ok := verifyVURCMAC c
  let nx := normSqRatQ c.x
  let ny := normSqRatQ c.y
  let dsq := distSqRatQ c.x c.y
  let nVurc := sumNat (c.outerCount :: c.innerCounts)
  let sinr : RatQ :=
    if hpos : (RatQ.add c.sigma2 c.interf).num > 0 then
      macSicSinr c.sig c.sigma2 c.interf hpos
    else RatQ.zero
  let snr : RatQ :=
    if hpos : c.sigma2.num > 0 then singleUserSnr c.sig c.sigma2 hpos else RatQ.zero
  "    {\n" ++
  "      \"id\": " ++ jStr v.id ++ ",\n" ++
  "      \"pillar\": \"FI4\",\n" ++
  "      \"law\": " ++ jStr v.law ++ ",\n" ++
  "      \"expected_accepted\": " ++ jBool v.expected ++ ",\n" ++
  "      \"lean_accepted\": " ++ jBool ok ++ ",\n" ++
  "      \"inputs\": {\n" ++
  "        \"x\": " ++ jRatList c.x ++ ",\n" ++
  "        \"y\": " ++ jRatList c.y ++ ",\n" ++
  "        \"r1\": " ++ jRat c.r1 ++ ",\n" ++
  "        \"r2\": " ++ jRat c.r2 ++ ",\n" ++
  "        \"d\": " ++ jRat c.d ++ ",\n" ++
  "        \"outer_count\": " ++ toString c.outerCount ++ ",\n" ++
  "        \"inner_counts\": " ++ jNatList c.innerCounts ++ ",\n" ++
  "        \"sig\": " ++ jRat c.sig ++ ",\n" ++
  "        \"sigma2\": " ++ jRat c.sigma2 ++ ",\n" ++
  "        \"interf\": " ++ jRat c.interf ++ "\n" ++
  "      },\n" ++
  "      \"outputs\": {\n" ++
  "        \"norm_sq_x\": " ++ jRat nx ++ ",\n" ++
  "        \"norm_sq_y\": " ++ jRat ny ++ ",\n" ++
  "        \"dist_sq\": " ++ jRat dsq ++ ",\n" ++
  "        \"n_vurc\": " ++ toString nVurc ++ ",\n" ++
  "        \"mac_sinr\": " ++ jRat sinr ++ ",\n" ++
  "        \"single_user_snr\": " ++ jRat snr ++ "\n" ++
  "      }\n" ++
  "    }"

private def emitTensorRM (v : TensorRMVector) : String :=
  let c := v.cert
  let ok := verifyTensorRM c
  let rLen := rmLen c.m
  let rDim := rmDim c.r c.m
  let rDist := rmDist c.r c.m
  let rGap := RatQ.sub (rmRate c.r (c.m - c.h)) (rmRate c.r c.m)
  let tDist := tensorDist c.tensorDists
  let tMax := tensorMaxDist c.tensorDists
  let tRad := tensorAdvRadius c.tensorDists
  "    {\n" ++
  "      \"id\": " ++ jStr v.id ++ ",\n" ++
  "      \"pillar\": \"FI5\",\n" ++
  "      \"law\": " ++ jStr v.law ++ ",\n" ++
  "      \"expected_accepted\": " ++ jBool v.expected ++ ",\n" ++
  "      \"lean_accepted\": " ++ jBool ok ++ ",\n" ++
  "      \"inputs\": {\n" ++
  "        \"r\": " ++ toString c.r ++ ",\n" ++
  "        \"m\": " ++ toString c.m ++ ",\n" ++
  "        \"h\": " ++ toString c.h ++ ",\n" ++
  "        \"erasure_count_claim\": " ++ toString c.erasureCountClaim ++ ",\n" ++
  "        \"tensor_dists\": " ++ jNatList c.tensorDists ++ ",\n" ++
  "        \"adv_errors_claim\": " ++ toString c.advErrorsClaim ++ "\n" ++
  "      },\n" ++
  "      \"outputs\": {\n" ++
  "        \"rm_len\": " ++ toString rLen ++ ",\n" ++
  "        \"rm_dim\": " ++ toString rDim ++ ",\n" ++
  "        \"rm_dist\": " ++ toString rDist ++ ",\n" ++
  "        \"rm_rate_gap\": " ++ jRat rGap ++ ",\n" ++
  "        \"tensor_dist\": " ++ toString tDist ++ ",\n" ++
  "        \"tensor_max_dist\": " ++ toString tMax ++ ",\n" ++
  "        \"tensor_adv_radius\": " ++ toString tRad ++ "\n" ++
  "      }\n" ++
  "    }"

private def emitPipeline (v : PipelineVector) : String :=
  let ok := verifyFiniteInfoPipeline v.c1 v.c2 v.c3 v.c4 v.c5
  let p1 := verifyMetaVLF v.c1
  let p2 := verifyORBGRAND v.c2
  let p3 := verifyEdgeworthQ v.c3
  let p4 := verifyVURCMAC v.c4
  let p5 := verifyTensorRM v.c5
  "    {\n" ++
  "      \"id\": " ++ jStr v.id ++ ",\n" ++
  "      \"pillar\": \"PIPELINE\",\n" ++
  "      \"law\": " ++ jStr v.law ++ ",\n" ++
  "      \"expected_accepted\": " ++ jBool v.expected ++ ",\n" ++
  "      \"lean_accepted\": " ++ jBool ok ++ ",\n" ++
  "      \"pillar_verdicts\": {\n" ++
  "        \"FI1\": " ++ jBool p1 ++ ",\n" ++
  "        \"FI2\": " ++ jBool p2 ++ ",\n" ++
  "        \"FI3\": " ++ jBool p3 ++ ",\n" ++
  "        \"FI4\": " ++ jBool p4 ++ ",\n" ++
  "        \"FI5\": " ++ jBool p5 ++ "\n" ++
  "      }\n" ++
  "    }"

def main : IO Unit := do
  -- FIPS 180-4 SHA-256 self-check on "abc"
  let fipsCheck := sha256Hex ("abc".toUTF8)
  if fipsCheck != "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad" then
    throw (IO.userError s!"SHA-256 self-check failed: got {fipsCheck}")
  let items : List String :=
    metaVlfVectors.map emitMetaVLF ++
    orbgrandVectors.map emitORBGRAND ++
    edgeworthQVectors.map emitEdgeworthQ ++
    vurcMacVectors.map emitVURCMAC ++
    tensorRmVectors.map emitTensorRM ++
    pipelineVectors.map emitPipeline
  let payload : String :=
    "{\n" ++
    "  \"schema\": \"finiteinfocert-golden-vectors-v1\",\n" ++
    "  \"lean_toolchain\": \"leanprover/lean4:v4.37.0\",\n" ++
    "  \"vector_count\": " ++ toString totalGoldenVectorCount ++ ",\n" ++
    "  \"vectors\": [\n" ++
    String.intercalate ",\n" items ++ "\n" ++
    "  ]\n" ++
    "}\n"
  let outDir : System.FilePath := ".." / "artifacts"
  IO.FS.createDirAll outDir
  let jsonPath := outDir / "golden_vectors.json"
  let shaPath := outDir / "golden_vectors.json.sha256"
  let rawBytes := payload.toUTF8
  IO.FS.writeBinFile jsonPath rawBytes
  let digest := sha256Hex rawBytes
  let shaLine := digest ++ "  golden_vectors.json\n"
  IO.FS.writeBinFile shaPath shaLine.toUTF8
  IO.println s!"Emitted {totalGoldenVectorCount} golden vectors to {jsonPath} (sha256={digest})"
