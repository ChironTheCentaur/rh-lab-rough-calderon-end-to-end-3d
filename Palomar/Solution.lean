/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import Mathlib
public import RoughCalderonEndToEnd3D

/-!
# Solution: Unconditional 3D `C²` and Rough `C^{1,α}` Calderón Uniqueness & Log-Stability from Weak `H¹(Q_L)` DtN Data
-/

set_option autoImplicit false
@[expose] public section

noncomputable section
namespace RoughCalderonEndToEnd3DChallenge
open MeasureTheory FourierTransform Metric Set Matrix _root_.InnerProductSpace Laplacian
open scoped RealInnerProductSpace

abbrev Rd (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev R3 := EuclideanSpace ℝ (Fin 3)
abbrev b3 : OrthonormalBasis (Fin 3) ℝ R3 := EuclideanSpace.basisFun (Fin 3) ℝ
abbrev AnisoMatR (d : ℕ) := Rd d → Matrix (Fin d) (Fin d) ℝ

noncomputable def isoMat3 (γ : R3 → ℝ) : AnisoMatR 3 :=
  fun x => γ x • (1 : Matrix (Fin 3) (Fin 3) ℝ)

def boxCoordEquiv {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) : (Fin d → ℝ) ≃ᵐ Rd d :=
  (MeasurableEquiv.toLp 2 (Fin d → ℝ)).trans b.repr.symm.toHomeomorph.toMeasurableEquiv
def boxCube (d : ℕ) (L : ℝ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun _ : Fin d => Set.Ioc (-L / 2) (L / 2)
def boxPoint {m : ℕ} (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1))) (j : Fin (m + 1))
    (t : ℝ) (y : Fin m → ℝ) : Rd (m + 1) :=
  boxCoordEquiv b (j.insertNth t y)
def boxSetND {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (L : ℝ) : Set (Rd d) :=
  {x : Rd d | ∀ j : Fin d, ⟪b j, x⟫ ∈ Set.Ioc (-L / 2) (L / 2)}
noncomputable def gradVec {d : ℕ} (u : Rd d → ℝ) (x : Rd d) : Fin d → ℝ :=
  fun i => fderiv ℝ u x (EuclideanSpace.single i 1)
def VanishesBoxBdryR (L : ℝ) (e : R3 → ℝ) : Prop :=
  ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
    e (boxPoint b3 j (L / 2) y) = 0 ∧ e (boxPoint b3 j (-L / 2) y) = 0

/-- Restricted Lebesgue measure on the 3D cube `Q_L = boxSetND b3 L`. -/
noncomputable abbrev μBox3 (L : ℝ) : Measure R3 := volume.restrict (boxSetND b3 L)

/-- Ambient `L²(Q_L; ℝ⁴)` Hilbert space carrying `(u, ∂₀u, ∂₁u, ∂₂u)`. -/
noncomputable abbrev H1Ambient (L : ℝ) := Lp (EuclideanSpace ℝ (Fin 4)) 2 (μBox3 L)

/-- Pointwise jet vector `(u(x), ∂₀u(x), ∂₁u(x), ∂₂u(x)) ∈ ℝ⁴`. -/
noncomputable def jet4 (u : R3 → ℝ) (x : R3) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (fun k : Fin 4 => Fin.cases (u x) (fun j : Fin 3 => gradVec u x j) k)

/-- `U ∈ L²(Q_L; ℝ⁴)` represents the `H¹(Q_L)` jet `(u, ∇u)` of `u : R3 → ℝ`. -/
def IsH1Jet (L : ℝ) (u : R3 → ℝ) (U : H1Ambient L) : Prop :=
  (U : R3 → EuclideanSpace ℝ (Fin 4)) =ᵐ[μBox3 L] jet4 u

/-- Hilbert Sobolev space `H¹(Q_L)` defined via distributional integration by parts against all
`C²` test functions vanishing on `∂Q_L`. -/
def H1Box3 (L : ℝ) : Set (H1Ambient L) :=
  { U : H1Ambient L |
    ∀ (φ : R3 → ℝ), ContDiff ℝ 2 φ → VanishesBoxBdryR L φ → ∀ j : Fin 3,
      ∫ x, ((U x : EuclideanSpace ℝ (Fin 4)) 0 * gradVec φ x j +
            (U x : EuclideanSpace ℝ (Fin 4)) j.succ * φ x) ∂(μBox3 L) = 0 }

/-- Zero-trace Sobolev space `H¹₀(Q_L)`: the `H¹`-norm closure of `C²` functions vanishing on `∂Q_L`. -/
def H10Box3 (L : ℝ) : Set (H1Ambient L) :=
  closure { U : H1Ambient L |
    ∃ (e : R3 → ℝ), ContDiff ℝ 2 e ∧ VanishesBoxBdryR L e ∧ IsH1Jet L e U }

/-- Weak anisotropic energy bilinear form `∫_{Q_L} (∇U)ᵀ A (∇V) dx` on `H¹(Q_L)`. -/
noncomputable def h1AnisoBilin (L : ℝ) (A : AnisoMatR 3) (U V : H1Ambient L) : ℝ :=
  ∫ x, dotProduct (fun i : Fin 3 => (U x : EuclideanSpace ℝ (Fin 4)) i.succ)
    ((A x).mulVec (fun j : Fin 3 => (V x : EuclideanSpace ℝ (Fin 4)) j.succ)) ∂(μBox3 L)

/-- Complexified weak isotropic energy bilinear form on `H¹(Q_L; ℂ) ≃ H1Ambient L × H1Ambient L`. -/
noncomputable def h1IsoBilinC (L : ℝ) (γ : R3 → ℝ) (U V : H1Ambient L × H1Ambient L) : ℂ :=
  ((h1AnisoBilin L (isoMat3 γ) U.1 V.1 - h1AnisoBilin L (isoMat3 γ) U.2 V.2 : ℝ) : ℂ) +
    Complex.I * ((h1AnisoBilin L (isoMat3 γ) U.1 V.2 + h1AnisoBilin L (isoMat3 γ) U.2 V.1 : ℝ) : ℂ)

/-- `U ∈ H¹(Q_L)` is weakly `γ`-harmonic: `∀ E ∈ H¹₀(Q_L), ∫_{Q_L} γ(x) ∇U · ∇E dx = 0`. -/
def IsWeakH1IsoHarmonic (L : ℝ) (γ : R3 → ℝ) (U : H1Ambient L) : Prop :=
  U ∈ H1Box3 L ∧ ∀ E ∈ H10Box3 L, h1AnisoBilin L (isoMat3 γ) U E = 0

/-- **Non-vacuous weak conormal `H¹(Q_L)` DtN equality (`Λ_{γ₁} = Λ_{γ₂}`):**
for every `C²` boundary data `g, h` with `H¹(Q_L)` jets `G, H`, the unique weak `γ₁`- and
`γ₂`-harmonic `H¹(Q_L)` Dirichlet lifts `U₁, U₂ ∈ G + H¹₀(Q_L)` satisfy
`∫_{Q_L} γ₁ ∇U₁ · ∇H dx = ∫_{Q_L} γ₂ ∇U₂ · ∇H dx`. -/
def HasEqualWeakH1IsoDtN (L : ℝ) (γ₁ γ₂ : R3 → ℝ) : Prop :=
  ∀ (g h : R3 → ℝ), ContDiff ℝ 2 g → ContDiff ℝ 2 h →
    ∀ (G H U₁ U₂ : H1Ambient L), IsH1Jet L g G → IsH1Jet L h H →
      IsWeakH1IsoHarmonic L γ₁ U₁ → U₁ - G ∈ H10Box3 L →
      IsWeakH1IsoHarmonic L γ₂ U₂ → U₂ - G ∈ H10Box3 L →
      h1AnisoBilin L (isoMat3 γ₁) U₁ H = h1AnisoBilin L (isoMat3 γ₂) U₂ H

/-- **Weak `H¹(Q_L; ℂ)` Conormal DtN Operator-Norm Proximity (`‖Λ_{γ₁} - Λ_{γ₂}‖_{H¹ → (H¹)^*} ≤ δ`):**
for all `C²` complex boundary traces `g₁, g₂` with `H¹(Q_L; ℂ)` jets `G₁, G₂` and their unique
complexified weak `γ₁`- and `γ₂`-harmonic `H¹(Q_L; ℂ)` Dirichlet lifts `U₁, U₂`,
`‖Λ_{γ₁}(G₁, G₂) - Λ_{γ₂}(G₁, G₂)‖ ≤ δ · ‖G₁‖_{H¹} · ‖G₂‖_{H¹}`. -/
def HasWeakH1IsoDtNCloseC (L : ℝ) (γ₁ γ₂ : R3 → ℝ) (δ : ℝ) : Prop :=
  ∀ (g₁ g₂ : R3 → ℂ), ContDiff ℝ 2 g₁ → ContDiff ℝ 2 g₂ →
    ∀ (G₁ G₂ U₁ U₂ : H1Ambient L × H1Ambient L),
      IsH1Jet L (fun x => (g₁ x).re) G₁.1 → IsH1Jet L (fun x => (g₁ x).im) G₁.2 →
      IsH1Jet L (fun x => (g₂ x).re) G₂.1 → IsH1Jet L (fun x => (g₂ x).im) G₂.2 →
      IsWeakH1IsoHarmonic L γ₁ U₁.1 → U₁.1 - G₁.1 ∈ H10Box3 L →
      IsWeakH1IsoHarmonic L γ₁ U₁.2 → U₁.2 - G₁.2 ∈ H10Box3 L →
      IsWeakH1IsoHarmonic L γ₂ U₂.1 → U₂.1 - G₁.1 ∈ H10Box3 L →
      IsWeakH1IsoHarmonic L γ₂ U₂.2 → U₂.2 - G₁.2 ∈ H10Box3 L →
      ‖h1IsoBilinC L γ₁ U₁ G₂ - h1IsoBilinC L γ₂ U₂ G₂‖ ≤
        δ * Real.sqrt (‖G₁.1‖ ^ 2 + ‖G₁.2‖ ^ 2) * Real.sqrt (‖G₂.1‖ ^ 2 + ‖G₂.2‖ ^ 2)

/-- Volume of the unit Euclidean ball in `ℝᵈ`. -/
noncomputable def unitBallVol (d : ℕ) : ℝ :=
  Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)

/-- Liouville Schrödinger potential `q = Δ(√γ) / √γ` for a real conductivity `γ`. -/
noncomputable def liouvillePotentialReal {d : ℕ} (γ : Rd d → ℝ) (x : Rd d) : ℂ :=
  laplacian (fun y => ((Real.sqrt (γ y) : ℝ) : ℂ)) x / ((Real.sqrt (γ x) : ℝ) : ℂ)

/-- Explicit closed-form `C²` Alessandrini logarithmic stability constant. -/
noncomputable def endToEndCalderonLogConst3D (L c_min C_max M₁ M S_H : ℝ) : ℝ :=
  let C_rem := 2 * M * (2 * L ^ (3 / 2 : ℝ) * (2 * L) ^ (3 / 2 : ℝ) + (2 * L) ^ 3)
  let C_h1 := (c_min⁻¹ + 3 * M₁ ^ 2 / (2 * c_min ^ 3)) * (4 * (2 * L) ^ 3) +
    (2 / c_min) * (2 * (2 * L) ^ 3 * (32 + (max (3 * L / Real.pi) 1) ^ 2 * (2 * M) ^ 2))
  let A_f := (3 / (4 * L ^ 2)) * C_h1 + (16 * L ^ 2 * M / Real.pi) * C_rem
  (L ^ 2 * C_max ^ 2 / (6 * c_min)) * (Real.sqrt (unitBallVol 3) * A_f + 2 * S_H)

/-- Explicit closed-form rough `C^{1,α}` CGO contraction constant. -/
noncomputable def roughCgoContrConst3D (L c_min M₁ L₁ α : ℝ) : ℝ :=
  let C_Dq := max (Real.sqrt 10 * L / Real.pi) (Real.sqrt 2)
  let C_Ddiv := max (12 * L) 7
  let C_q := (105 / (32 * c_min)) * L₁ * (Real.sqrt 3) ^ α + 3 * M₁ ^ 2 / (4 * c_min ^ 2)
  let C_η := (2 ^ α / (2 * c_min)) * L₁ * (Real.sqrt 3) ^ (1 + α)
  let C_a := Real.sqrt 3 * M₁ / (2 * c_min)
  C_Dq * C_q + 3 * (C_Ddiv + C_Dq * C_a) * C_η * (1 + 2 * Real.sqrt 2 + C_a)

/-- Explicit closed-form rough `C^{1,α}` CGO source constant. -/
noncomputable def roughCgoSrcConst3D (L c_min M₁ L₁ α : ℝ) : ℝ :=
  let C_Dq := max (Real.sqrt 10 * L / Real.pi) (Real.sqrt 2)
  let C_Ddiv := max (12 * L) 7
  let C_q := (105 / (32 * c_min)) * L₁ * (Real.sqrt 3) ^ α + 3 * M₁ ^ 2 / (4 * c_min ^ 2)
  let C_η := (2 ^ α / (2 * c_min)) * L₁ * (Real.sqrt 3) ^ (1 + α)
  let C_a := Real.sqrt 3 * M₁ / (2 * c_min)
  C_Dq * C_q + 3 * (C_Ddiv + C_Dq * C_a) * C_η * (2 * Real.sqrt 2 + C_a)

/-- Explicit closed-form rough `C^{1,α}` bilinear perturbation constant. -/
noncomputable def roughBilinPerturbConst3D (L c_min M₁ L₁ α : ℝ) : ℝ :=
  let C_η := (2 ^ α / (2 * c_min)) * L₁ * (Real.sqrt 3) ^ (1 + α)
  let C_a := Real.sqrt 3 * M₁ / (2 * c_min)
  let R0 := 2 * roughCgoSrcConst3D L c_min M₁ L₁ α
  C_η * (2 * L) ^ 3 *
    ((1 / 2 + 3 * C_a + 3 * C_a ^ 2) * (1 + R0) ^ 2 +
      2 * Real.sqrt 3 * (2 * Real.sqrt 2 + C_a) * (1 + R0) * R0 + R0 ^ 2)

/-- Explicit closed-form rough `C^{1,α}` distributional mollification difference constant. -/
noncomputable def distMollDiffConst3D (L c_min M₁ L₁ α : ℝ) : ℝ :=
  let C_da := (1 / (2 * c_min) + Real.sqrt 3 * M₁ / (2 * c_min ^ 2)) * L₁ * (Real.sqrt 3) ^ α
  L ^ 3 * C_da * (6 * Real.pi + 3 * M₁ / c_min)

/-- Explicit closed-form rough `C^{1,α}` CGO `H¹` factor constant. -/
noncomputable def roughCgoH1FactorConst3D (L c_min M₁ L₁ α : ℝ) : ℝ :=
  let R0 := 2 * roughCgoSrcConst3D L c_min M₁ L₁ α
  (c_min⁻¹ + 3 * M₁ ^ 2 / (2 * c_min ^ 3)) * (2 * (2 * L) ^ 3 * (1 + R0 ^ 2)) +
    (2 / c_min) * (2 * (2 * L) ^ 3 * (16 * (1 + R0 ^ 2) + R0 ^ 2))

/-- Explicit closed-form rough `C^{1,α}` DtN remainder constant. -/
noncomputable def roughDtNRemConst3D (L c_min M₁ L₁ α : ℝ) : ℝ :=
  let C_q := (105 / (32 * c_min)) * L₁ * (Real.sqrt 3) ^ α + 3 * M₁ ^ 2 / (4 * c_min ^ 2)
  let R0 := 2 * roughCgoSrcConst3D L c_min M₁ L₁ α
  2 * C_q * (2 * L) ^ 3 * (2 * R0 + R0 ^ 2) +
    8 * Real.pi ^ 2 * roughBilinPerturbConst3D L c_min M₁ L₁ α +
    4 * distMollDiffConst3D L c_min M₁ L₁ α

/-- Explicit closed-form rough `C^{1,α}` end-to-end logarithmic stability constant. -/
noncomputable def roughCalderonEndToEndLogConst3D (L c_min C_max M₁ L₁ α : ℝ) : ℝ :=
  let C_h1 := roughCgoH1FactorConst3D L c_min M₁ L₁ α
  let C_rem := roughDtNRemConst3D L c_min M₁ L₁ α
  let A_low := (3 / (32 * L ^ 3)) * C_h1 + 2 * C_rem
  let M_φ := L ^ (3 / 2 : ℝ) * (C_max ^ 2 / (2 * c_min))
  let M_dφ := L ^ (3 / 2 : ℝ) * (M₁ * C_max / c_min) * (1 + C_max / (2 * c_min))
  let L_a := L₁ / (2 * c_min) + M₁ * (M₁ + C_max) / (2 * c_min ^ 2)
  let K_tail := 2 * (1 + 35 * Real.sqrt 3 / (32 * Real.pi)) * (L + 4) ^ (3 / 2 : ℝ) *
    (Real.sqrt 3) ^ α
  let C_E := M_φ * Real.sqrt (unitBallVol 3) * A_low +
    6 * M_dφ * K_tail * L_a + 6 * M_φ * K_tail * (M₁ / c_min) * L_a
  let θ := α * (2 * α - 1) / (2 * α + 7)
  Real.sqrt ((L ^ 2 * C_max ^ 2 / (3 * c_min)) * C_E) * (8 * L) ^ θ

/-- Compact closed 3D cube `[-L/2, L/2]³`. -/
noncomputable def closedBox3 (L : ℝ) : Set R3 :=
  boxCoordEquiv b3 '' (Set.univ.pi fun _ : Fin 3 => Set.Icc (-L / 2) (L / 2))

/-- Boundary `∂([-L/2, L/2]³)` of the closed 3D cube (all 6 faces, 12 edges, and 8 corners). -/
def boxBdry3 (L : ℝ) : Set R3 :=
  { x : R3 | x ∈ closedBox3 L ∧ ∃ j : Fin 3, |x j| = L / 2 }

section Bridge

private lemma inner_vec_ibpTestVec (v : EuclideanSpace ℝ (Fin 4))
    (φ : MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.R3 → ℝ) (j : Fin 3)
    (x : MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.R3) :
    ⟪v, MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.ibpTestVec φ j x⟫ =
      v 0 * MathlibExt.Analysis.Scattering.AnisotropicCalderon3D.gradVec φ x j +
      v j.succ * φ x := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  have h1 : (1 : Fin 4) = Fin.succ 0 := rfl
  have h2 : (2 : Fin 4) = Fin.succ 1 := rfl
  have h3 : (3 : Fin 4) = Fin.succ 2 := rfl
  simp only [star_trivial, dotProduct, Fin.sum_univ_four,
    MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.ibpTestVec, WithLp.ofLp_toLp, h1, h2, h3]
  fin_cases j <;> simp [Fin.succ] <;> ring

private lemma inner_ibpTestLp_eq (L : ℝ)
    (U : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L)
    (φ : MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.R3 → ℝ)
    (hφ : ContDiff ℝ 2 φ) (j : Fin 3) :
    ⟪U, MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.ibpTestLp L φ
          (hφ.of_le (by norm_num)) j⟫ =
      ∫ x, ((U x : EuclideanSpace ℝ (Fin 4)) 0 *
            MathlibExt.Analysis.Scattering.AnisotropicCalderon3D.gradVec φ x j +
            (U x : EuclideanSpace ℝ (Fin 4)) j.succ * φ x)
        ∂(MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.μBox3 L) := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.memLp_two_μBox3_of_continuous L
    (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.continuous_ibpTestVec
      (hφ.of_le (by norm_num)) j)).coeFn_toLp] with x hx
  dsimp only [MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.ibpTestLp]
  rw [hx, inner_vec_ibpTestVec]

private lemma mem_H1Box3_iff (L : ℝ) (U : H1Ambient L) :
    U ∈ H1Box3 L ↔ U ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L := by
  let U' : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L := U
  constructor
  · intro hU φ hφ hb j
    exact (inner_ibpTestLp_eq L U' φ hφ j).trans (hU φ hφ hb j)
  · intro hU φ hφ hb j
    exact (inner_ibpTestLp_eq L U' φ hφ j).symm.trans (hU φ hφ hb j)

private lemma isH1Jet_embH1 {L : ℝ} (hL : 0 < L) {u : R3 → ℝ} (hu : ContDiff ℝ 1 u) :
    IsH1Jet L u (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL u hu).1 :=
  (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.memLp_two_μBox3_of_continuous L
    (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.continuous_jet4 hu)).coeFn_toLp

private lemma eq_embH1_of_isH1Jet {L : ℝ} (hL : 0 < L) {u : R3 → ℝ} (hu : ContDiff ℝ 1 u)
    {U : H1Ambient L} (hU : IsH1Jet L u U) :
    U = (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL u hu).1 :=
  Lp.ext (hU.trans (isH1Jet_embH1 hL hu).symm)

private lemma mem_closure_ext_h10Pre_iff {L : ℝ} (hL : 0 < L)
    (U : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L) :
    U ∈ closure (Subtype.val '' (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
        Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L))) ↔
      ∃ hU : U ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L,
        (⟨U, hU⟩ : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L) ∈
          MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H10Box3 L hL := by
  have hcl : closure (Subtype.val '' (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
        Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L))) =
      Subtype.val '' closure (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
        Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L)) := by
    apply Set.Subset.antisymm
    · have hclosed_img : IsClosed (Subtype.val '' closure
          (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
            Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L))) := by
        obtain ⟨t, ht_closed, ht_eq⟩ := isClosed_induced_iff.mp
          (isClosed_closure (s := (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
            Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L))))
        have himg_eq : Subtype.val '' closure
            (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
              Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L)) =
            t ∩ (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L :
              Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L)) := by
          rw [← ht_eq]
          ext x
          constructor
          · rintro ⟨⟨y, hy⟩, hyt, rfl⟩
            exact ⟨hyt, hy⟩
          · rintro ⟨hxt, hx⟩
            exact ⟨⟨x, hx⟩, hxt, rfl⟩
        rw [himg_eq]
        exact ht_closed.inter (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.isClosed_H1Box3 L)
      exact hclosed_img.closure_subset_iff.mpr (Set.image_mono subset_closure)
    · exact image_closure_subset_closure_image continuous_subtype_val
  rw [hcl]
  constructor
  · rintro ⟨⟨V, hV⟩, hmem, rfl⟩
    exact ⟨hV, hmem⟩
  · rintro ⟨hU, hmem⟩
    exact ⟨⟨U, hU⟩, hmem, rfl⟩

private lemma mem_H10Box3_iff {L : ℝ} (hL : 0 < L) (U : H1Ambient L) :
    U ∈ H10Box3 L ↔
      ∃ hU : U ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L,
        (⟨U, hU⟩ : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L) ∈
          MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H10Box3 L hL := by
  let U' : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L := U
  have hset : ({ V : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L |
        ∃ (e : R3 → ℝ), ContDiff ℝ 2 e ∧ VanishesBoxBdryR L e ∧ IsH1Jet L e V }) =
      Subtype.val '' (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
        Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L)) := by
    ext V
    constructor
    · rintro ⟨e, he, hb, hjet⟩
      exact ⟨MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL e
          (he.of_le (by norm_num)),
        ⟨e, he, hb, rfl⟩,
        (eq_embH1_of_isH1Jet hL (he.of_le (by norm_num)) hjet).symm⟩
    · rintro ⟨_, ⟨e, he, hb, rfl⟩, rfl⟩
      exact ⟨e, he, hb, isH1Jet_embH1 hL (he.of_le (by norm_num))⟩
  have hcl_eq : closure ({ V : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L |
        ∃ (e : R3 → ℝ), ContDiff ℝ 2 e ∧ VanishesBoxBdryR L e ∧ IsH1Jet L e V }) =
      closure (Subtype.val '' (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
        Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L))) :=
    congrArg closure hset
  have hiff : U' ∈ closure ({ V : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L |
        ∃ (e : R3 → ℝ), ContDiff ℝ 2 e ∧ VanishesBoxBdryR L e ∧ IsH1Jet L e V }) ↔
      ∃ hU : U' ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L,
        (⟨U', hU⟩ : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L) ∈
          MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H10Box3 L hL := by
    rw [hcl_eq]
    exact mem_closure_ext_h10Pre_iff hL U'
  exact hiff

private lemma isWeakIsoHarmonic_iff {L : ℝ} (hL : 0 < L) (γ : R3 → ℝ) (U : H1Ambient L) :
    IsWeakH1IsoHarmonic L γ U ↔
      ∃ hU : U ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L,
        ∀ e ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H10Box3 L hL,
          MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h1AnisoBilin L (isoMat3 γ) ⟨U, hU⟩ e = 0 := by
  constructor
  · rintro ⟨hU, hharm⟩
    refine ⟨(mem_H1Box3_iff L U).mp hU, fun e he => ?_⟩
    exact hharm e.1 ((mem_H10Box3_iff hL e.1).mpr ⟨e.2, he⟩)
  · rintro ⟨hU, hharm⟩
    refine ⟨(mem_H1Box3_iff L U).mpr hU, fun E hE => ?_⟩
    obtain ⟨hE1, hE0⟩ := (mem_H10Box3_iff hL E).mp hE
    exact hharm ⟨E, hE1⟩ hE0

private lemma hasEqualWeakH1IsoDtN_toExt {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁_cont : Continuous γ₁) (hγ₂_cont : Continuous γ₂)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hdtn : HasEqualWeakH1IsoDtN L γ₁ γ₂) :
    MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.HasEqualWeakH1AnisoDtN hL hc_min
      (MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.continuous_isoMat3 hγ₁_cont)
      (MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.continuous_isoMat3 hγ₂_cont)
      (MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.isAnisoElliptic_isoMat3 hbnd₁)
      (MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.isAnisoElliptic_isoMat3 hbnd₂) := by
  intro g h hg hh
  let hA₁ := MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.continuous_isoMat3 hγ₁_cont
  let hA₂ := MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.continuous_isoMat3 hγ₂_cont
  let hE₁ := MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.isAnisoElliptic_isoMat3 hbnd₁
  let hE₂ := MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.isAnisoElliptic_isoMat3 hbnd₂
  let G := MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL g (hg.of_le (by norm_num))
  let H := MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL h (hh.of_le (by norm_num))
  let U₁ := MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift hL hc_min hA₁ hE₁ G
  let U₂ := MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift hL hc_min hA₂ hE₂ G
  have hU₁ : IsWeakH1IsoHarmonic L γ₁ U₁.1 :=
    (isWeakIsoHarmonic_iff hL γ₁ U₁.1).mpr ⟨U₁.2,
      MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift_harmonic hL hc_min hA₁ hE₁ G⟩
  have hU₂ : IsWeakH1IsoHarmonic L γ₂ U₂.1 :=
    (isWeakIsoHarmonic_iff hL γ₂ U₂.1).mpr ⟨U₂.2,
      MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift_harmonic hL hc_min hA₂ hE₂ G⟩
  have hsub₁ : U₁.1 - G.1 ∈ H10Box3 L :=
    (mem_H10Box3_iff hL _).mpr ⟨(U₁ - G).2,
      MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift_sub_mem hL hc_min hA₁ hE₁ G⟩
  have hsub₂ : U₂.1 - G.1 ∈ H10Box3 L :=
    (mem_H10Box3_iff hL _).mpr ⟨(U₂ - G).2,
      MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift_sub_mem hL hc_min hA₂ hE₂ G⟩
  exact hdtn g h hg hh G.1 H.1 U₁.1 U₂.1
    (isH1Jet_embH1 hL (hg.of_le (by norm_num)))
    (isH1Jet_embH1 hL (hh.of_le (by norm_num)))
    hU₁ hsub₁ hU₂ hsub₂

private lemma h1NormSqC_eq_norm_sq (L : ℝ)
    (u : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3C L) :
    ‖u.1.1‖ ^ 2 + ‖u.2.1‖ ^ 2 =
      MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.h1NormSqC L u := by
  have h1 : ‖u.1.1‖ ^ 2 =
      MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h1ValNormSq L u.1 +
      MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h1GradNormSq L u.1 :=
    MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h1_norm_sq_eq L u.1
  have h2 : ‖u.2.1‖ ^ 2 =
      MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h1ValNormSq L u.2 +
      MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h1GradNormSq L u.2 :=
    MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h1_norm_sq_eq L u.2
  unfold MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.h1NormSqC
  linarith

private lemma hasWeakH1IsoDtNCloseC_toExt {L c_min C_max δ : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁_cont : Continuous γ₁) (hγ₂_cont : Continuous γ₂)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hdtn_δ : HasWeakH1IsoDtNCloseC L γ₁ γ₂ δ) :
    ∀ {g₁ g₂ : R3 → ℂ} (hg₁ : ContDiff ℝ 2 g₁) (hg₂ : ContDiff ℝ 2 g₂),
      ‖MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.weakIsoDtNPairingC hL hc_min hγ₁_cont hbnd₁
          (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1C L hL g₁ (hg₁.of_le (by norm_num)))
          (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1C L hL g₂ (hg₂.of_le (by norm_num))) -
        MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.weakIsoDtNPairingC hL hc_min hγ₂_cont hbnd₂
          (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1C L hL g₁ (hg₁.of_le (by norm_num)))
          (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1C L hL g₂ (hg₂.of_le (by norm_num)))‖ ≤
        δ * Real.sqrt (MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.h1NormSqC L
              (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1C L hL g₁ (hg₁.of_le (by norm_num)))) *
            Real.sqrt (MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.h1NormSqC L
              (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1C L hL g₂ (hg₂.of_le (by norm_num)))) := by
  intro g₁ g₂ hg₁ hg₂
  let hA₁ := MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.continuous_isoMat3 hγ₁_cont
  let hA₂ := MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.continuous_isoMat3 hγ₂_cont
  let hE₁ := MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.isAnisoElliptic_isoMat3 hbnd₁
  let hE₂ := MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.isAnisoElliptic_isoMat3 hbnd₂
  let G₁ := MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1C L hL g₁ (hg₁.of_le (by norm_num))
  let G₂ := MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1C L hL g₂ (hg₂.of_le (by norm_num))
  let U₁ := MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLiftC hL hc_min hA₁ hE₁ G₁
  let U₂ := MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLiftC hL hc_min hA₂ hE₂ G₁
  have hle := hdtn_δ g₁ g₂ hg₁ hg₂ (G₁.1.1, G₁.2.1) (G₂.1.1, G₂.2.1) (U₁.1.1, U₁.2.1) (U₂.1.1, U₂.2.1)
    (isH1Jet_embH1 hL (Complex.reCLM.contDiff.comp (hg₁.of_le (by norm_num))))
    (isH1Jet_embH1 hL (Complex.imCLM.contDiff.comp (hg₁.of_le (by norm_num))))
    (isH1Jet_embH1 hL (Complex.reCLM.contDiff.comp (hg₂.of_le (by norm_num))))
    (isH1Jet_embH1 hL (Complex.imCLM.contDiff.comp (hg₂.of_le (by norm_num))))
    ((isWeakIsoHarmonic_iff hL γ₁ U₁.1.1).mpr ⟨U₁.1.2,
      MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift_harmonic hL hc_min hA₁ hE₁ G₁.1⟩)
    ((mem_H10Box3_iff hL _).mpr ⟨(U₁.1 - G₁.1).2,
      MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift_sub_mem hL hc_min hA₁ hE₁ G₁.1⟩)
    ((isWeakIsoHarmonic_iff hL γ₁ U₁.2.1).mpr ⟨U₁.2.2,
      MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift_harmonic hL hc_min hA₁ hE₁ G₁.2⟩)
    ((mem_H10Box3_iff hL _).mpr ⟨(U₁.2 - G₁.2).2,
      MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift_sub_mem hL hc_min hA₁ hE₁ G₁.2⟩)
    ((isWeakIsoHarmonic_iff hL γ₂ U₂.1.1).mpr ⟨U₂.1.2,
      MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift_harmonic hL hc_min hA₂ hE₂ G₁.1⟩)
    ((mem_H10Box3_iff hL _).mpr ⟨(U₂.1 - G₁.1).2,
      MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift_sub_mem hL hc_min hA₂ hE₂ G₁.1⟩)
    ((isWeakIsoHarmonic_iff hL γ₂ U₂.2.1).mpr ⟨U₂.2.2,
      MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift_harmonic hL hc_min hA₂ hE₂ G₁.2⟩)
    ((mem_H10Box3_iff hL _).mpr ⟨(U₂.2 - G₁.2).2,
      MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift_sub_mem hL hc_min hA₂ hE₂ G₁.2⟩)
  have hle' : ‖MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.weakIsoDtNPairingC hL hc_min hγ₁_cont hbnd₁ G₁ G₂ -
        MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.weakIsoDtNPairingC hL hc_min hγ₂_cont hbnd₂ G₁ G₂‖ ≤
      δ * Real.sqrt (‖G₁.1.1‖ ^ 2 + ‖G₁.2.1‖ ^ 2) * Real.sqrt (‖G₂.1.1‖ ^ 2 + ‖G₂.2.1‖ ^ 2) :=
    hle
  rw [h1NormSqC_eq_norm_sq L G₁, h1NormSqC_eq_norm_sq L G₂] at hle'
  exact hle'

end Bridge

theorem exists_unique_weakIsoDirichletLift {L c_min C_max : ℝ}
    (hL : 0 < L) (hc_min : 0 < c_min) {γ : R3 → ℝ}
    (hγ_cont : Continuous γ) (hbnd : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max) :
    ∀ G ∈ H1Box3 L, ∃! U : H1Ambient L, IsWeakH1IsoHarmonic L γ U ∧ U - G ∈ H10Box3 L := by
  intro G hG
  let hA := MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.continuous_isoMat3 hγ_cont
  let hE := MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.isAnisoElliptic_isoMat3 hbnd
  let g : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L :=
    ⟨G, (mem_H1Box3_iff L G).mp hG⟩
  let u := MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift hL hc_min hA hE g
  refine ⟨u.1, ⟨(isWeakIsoHarmonic_iff hL γ u.1).mpr ⟨u.2,
    MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift_harmonic hL hc_min hA hE g⟩,
    (mem_H10Box3_iff hL _).mpr ⟨(u - g).2,
      MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift_sub_mem hL hc_min hA hE g⟩⟩, ?_⟩
  rintro V ⟨hV_harm, hV_sub⟩
  obtain ⟨hV_mem, hV_h⟩ := (isWeakIsoHarmonic_iff hL γ V).mp hV_harm
  obtain ⟨_, hV_0⟩ := (mem_H10Box3_iff hL _).mp hV_sub
  exact congrArg Subtype.val
    (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift_unique
      hL hc_min hA hE hV_0 hV_h)

theorem iso_bdry_fderiv_determination_3D_H1 {L c_min C_max L₁ α : ℝ}
    (hL : 0 < L) (hc_min : 0 < c_min) (hL₁ : 0 ≤ L₁) (hα0 : 0 < α) (hα1 : α ≤ 1)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 1 γ₁) (hγ₂ : ContDiff ℝ 1 γ₂)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hhol₁ : ∀ x ∈ closedBox3 L, ∀ y ∈ closedBox3 L,
      ‖fderiv ℝ γ₁ x - fderiv ℝ γ₁ y‖ ≤ L₁ * ‖x - y‖ ^ α)
    (hhol₂ : ∀ x ∈ closedBox3 L, ∀ y ∈ closedBox3 L,
      ‖fderiv ℝ γ₂ x - fderiv ℝ γ₂ y‖ ≤ L₁ * ‖x - y‖ ^ α)
    (hdtn : HasEqualWeakH1IsoDtN L γ₁ γ₂) :
    ∀ p ∈ boxBdry3 L, γ₁ p = γ₂ p ∧ fderiv ℝ γ₁ p = fderiv ℝ γ₂ p := by
  have hdtn' := hasEqualWeakH1IsoDtN_toExt hL hc_min hγ₁.continuous hγ₂.continuous hbnd₁ hbnd₂ hdtn
  intro p hp
  exact ⟨MathlibExt.Analysis.Scattering.UnconditionalRoughCalderon3D.iso_bdry_value_determination_3D_H1
      hL hc_min hγ₁ hγ₂ hbnd₁ hbnd₂ hdtn' p hp,
    MathlibExt.Analysis.Scattering.UnconditionalRoughCalderon3D.iso_bdry_fderiv_determination_3D_H1
      hL hc_min hL₁ hα0 hα1 hγ₁ hγ₂ hbnd₁ hbnd₂ hhol₁ hhol₂ hdtn' p hp⟩

theorem unconditional_rough_c1_alpha_calderon_3D_H1 {L c_min C_max L₁ α : ℝ}
    (hL : 0 < L) (hc_min : 0 < c_min) (hL₁ : 0 ≤ L₁) (hα_lo : 1 / 2 < α) (hα_hi : α ≤ 1)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 1 γ₁) (hγ₂ : ContDiff ℝ 1 γ₂)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hhol₁ : ∀ x ∈ closedBox3 (3 * L), ∀ y ∈ closedBox3 (3 * L),
      ‖fderiv ℝ γ₁ x - fderiv ℝ γ₁ y‖ ≤ L₁ * ‖x - y‖ ^ α)
    (hhol₂ : ∀ x ∈ closedBox3 (3 * L), ∀ y ∈ closedBox3 (3 * L),
      ‖fderiv ℝ γ₂ x - fderiv ℝ γ₂ y‖ ≤ L₁ * ‖x - y‖ ^ α)
    (hdtn : HasEqualWeakH1IsoDtN L γ₁ γ₂) :
    ∀ x ∈ closedBox3 L, γ₁ x = γ₂ x :=
  MathlibExt.Analysis.Scattering.UnconditionalRoughCalderon3D.unconditional_rough_c1_alpha_calderon_3D_H1
    hL hc_min hL₁ hα_lo hα_hi hγ₁ hγ₂ hbnd₁ hbnd₂ hhol₁ hhol₂
    (hasEqualWeakH1IsoDtN_toExt hL hc_min hγ₁.continuous hγ₂.continuous hbnd₁ hbnd₂ hdtn)

theorem unconditional_c2_calderon_3D_H1 {L c_min C_max : ℝ}
    (hL : 0 < L) (hc_min : 0 < c_min)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 2 γ₁) (hγ₂ : ContDiff ℝ 2 γ₂)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hdtn : HasEqualWeakH1IsoDtN L γ₁ γ₂) :
    ∀ x ∈ closedBox3 L, γ₁ x = γ₂ x :=
  MathlibExt.Analysis.Scattering.UnconditionalRoughCalderon3D.unconditional_c2_calderon_3D_H1
    hL hc_min hγ₁ hγ₂ hbnd₁ hbnd₂
    (hasEqualWeakH1IsoDtN_toExt hL hc_min hγ₁.continuous hγ₂.continuous hbnd₁ hbnd₂ hdtn)

theorem unconditional_calderon_3D_nonvacuous {L : ℝ} (hL : 0 < L) :
    ∃ (γ : R3 → ℝ), ContDiff ℝ 2 γ ∧ (∀ x, (2 : ℝ) ≤ γ x ∧ γ x ≤ 4) ∧
      (∀ x ∈ boxBdry3 L, γ x ≠ 1) ∧ (∃ x y : R3, γ x ≠ γ y) ∧
      HasEqualWeakH1IsoDtN L γ γ := by
  obtain ⟨γ, hγ, hbnd, hne1, hnonconst, _⟩ :=
    MathlibExt.Analysis.Scattering.UnconditionalRoughCalderon3D.unconditional_calderon_3D_nonvacuous hL
  refine ⟨γ, hγ, hbnd, hne1, hnonconst, ?_⟩
  intro g h hg hh G H U₁ U₂ hG _ hU₁ hsub₁ hU₂ hsub₂
  have hG_eq := eq_embH1_of_isH1Jet hL (hg.of_le (by norm_num)) hG
  have hG_mem : G ∈ H1Box3 L := by
    rw [hG_eq]
    exact (mem_H1Box3_iff L _).mpr
      (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL g (hg.of_le (by norm_num))).2
  obtain ⟨U₀, _, huniq⟩ := exists_unique_weakIsoDirichletLift hL (by norm_num : (0 : ℝ) < 2)
    hγ.continuous hbnd G hG_mem
  have h12 : U₁ = U₂ := (huniq U₁ ⟨hU₁, hsub₁⟩).trans (huniq U₂ ⟨hU₂, hsub₂⟩).symm
  rw [h12]

theorem calderon_end_to_end_log_stability_3D_H1 {X : Set R3} (hX : MeasurableSet X)
    {R L c_min C_max M₁ M α S_H δ : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (hRL : 2 * R < L)
    (hc_min : 0 < c_min) (hc_le : c_min ≤ C_max)
    (hM₁ : 0 ≤ M₁) (hM : 0 ≤ M) (hα : 0 < α) (hSH : 0 ≤ S_H) (hδ0 : 0 < δ)
    (hδ_small : max (Real.exp (8 * L))
      (max (Real.exp (16 * L ^ 2 * M / Real.pi))
        (Real.exp ((32 * Real.pi * L) ^ ((2 * α + 3) / (2 * α + 1))))) ≤ 1 / δ)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 2 γ₁) (hγ₂ : ContDiff ℝ 2 γ₂)
    (hγ₁pos : ∀ x, 0 < γ₁ x) (hγ₂pos : ∀ x, 0 < γ₂ x)
    (hsupp₁ : tsupport (fun x => γ₁ x - 1) ⊆ X) (hsupp₂ : tsupport (fun x => γ₂ x - 1) ⊆ X)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hgrad₁ : ∀ x ∈ boxSetND b3 L, ∀ j : Fin 3, |fderiv ℝ γ₁ x (b3 j)| ≤ M₁)
    (hgrad₂ : ∀ x ∈ boxSetND b3 L, ∀ j : Fin 3, |fderiv ℝ γ₂ x (b3 j)| ≤ M₁)
    (hq₁_le : ∀ x, ‖liouvillePotentialReal γ₁ x‖ ≤ M)
    (hq₂_le : ∀ x, ‖liouvillePotentialReal γ₂ x‖ ≤ M)
    (hsob₁_int : Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖𝓕 (liouvillePotentialReal γ₁) ζ‖ ^ 2)
      volume)
    (hsob₁_le : ∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (liouvillePotentialReal γ₁) ζ‖ ^ 2 ≤ S_H ^ 2)
    (hsob₂_int : Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖𝓕 (liouvillePotentialReal γ₂) ζ‖ ^ 2)
      volume)
    (hsob₂_le : ∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (liouvillePotentialReal γ₂) ζ‖ ^ 2 ≤ S_H ^ 2)
    (hdtn_δ : HasWeakH1IsoDtNCloseC L γ₁ γ₂ δ) :
    Real.sqrt (∫ x in boxSetND b3 L, (γ₁ x - γ₂ x) ^ 2) ≤
      endToEndCalderonLogConst3D L c_min C_max M₁ M S_H *
        (Real.log (1 / δ)) ^ (-(2 * α / (2 * α + 3))) :=
  MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.calderon_end_to_end_log_stability_3D_H1
    hX hR hXsub hRL hc_min hc_le hM₁ hM hα hSH hδ0 hδ_small hγ₁ hγ₂ hγ₁pos hγ₂pos
    hsupp₁ hsupp₂ hbnd₁ hbnd₂ hgrad₁ hgrad₂ hq₁_le hq₂_le hsob₁_int hsob₁_le hsob₂_int hsob₂_le
    (hasWeakH1IsoDtNCloseC_toExt (by linarith : 0 < L) hc_min hγ₁.continuous hγ₂.continuous hbnd₁ hbnd₂ hdtn_δ)

theorem rough_c1_alpha_calderon_log_stability_3D_H1 {X : Set R3}
    {R L c_min C_max M₁ L₁ α δ : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (hRL : 2 * R < L) (hc_min : 0 < c_min) (hM₁ : 0 ≤ M₁) (hL₁ : 0 ≤ L₁)
    (hα_lo : 1 / 2 < α) (hα_hi : α ≤ 1) (hδ0 : 0 < δ)
    (hδ_small : max (Real.exp (8 * L * Real.pi ^ 2))
      (max (Real.exp (32 * L * Real.sqrt 3 / (L - 2 * R)))
        (Real.exp (8 * L * (2 * roughCgoContrConst3D L c_min M₁ L₁ α) ^ (1 / α)))) ≤ 1 / δ)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 1 γ₁) (hγ₂ : ContDiff ℝ 1 γ₂)
    (hsupp₁ : tsupport (fun x => γ₁ x - 1) ⊆ X) (hsupp₂ : tsupport (fun x => γ₂ x - 1) ⊆ X)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hgrad₁ : ∀ z : R3, ‖fderiv ℝ γ₁ z‖ ≤ M₁) (hgrad₂ : ∀ z : R3, ‖fderiv ℝ γ₂ z‖ ≤ M₁)
    (hhol₁ : ∀ x y : R3, ‖fderiv ℝ γ₁ x - fderiv ℝ γ₁ y‖ ≤ L₁ * ‖x - y‖ ^ α)
    (hhol₂ : ∀ x y : R3, ‖fderiv ℝ γ₂ x - fderiv ℝ γ₂ y‖ ≤ L₁ * ‖x - y‖ ^ α)
    (hdtn_δ : HasWeakH1IsoDtNCloseC L γ₁ γ₂ δ) :
    Real.sqrt (∫ x in boxSetND b3 L, (γ₁ x - γ₂ x) ^ 2) ≤
      roughCalderonEndToEndLogConst3D L c_min C_max M₁ L₁ α *
        (Real.log (1 / δ)) ^ (-(α * (2 * α - 1) / (2 * α + 7))) :=
  MathlibExt.Analysis.Scattering.RoughCalderonEndToEnd3D.rough_c1_alpha_calderon_log_stability_3D_H1
    hR hXsub hRL hc_min hM₁ hL₁ hα_lo hα_hi hδ0 hδ_small hγ₁ hγ₂ hsupp₁ hsupp₂ hbnd₁ hbnd₂
    hgrad₁ hgrad₂ hhol₁ hhol₂
    (hasWeakH1IsoDtNCloseC_toExt (by linarith : 0 < L) hc_min hγ₁.continuous hγ₂.continuous hbnd₁ hbnd₂ hdtn_δ)

end RoughCalderonEndToEnd3DChallenge
end
