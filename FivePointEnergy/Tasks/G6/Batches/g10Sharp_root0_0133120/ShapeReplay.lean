module

public import FivePointEnergy.Tasks.G6.FrameDeterminantBounds
public import FivePointEnergy.Tasks.G6.LocalNormalForm.ShapeBox
import all FivePointEnergy.Tasks.G6.LocalNormalForm
import all FivePointEnergy.Tasks.G6.LocalNormalForm.Reference
import all FivePointEnergy.Tasks.G6.LocalNormalForm.ShapeBox
public import FivePointEnergy.Tasks.G6.GroupedOppositeBound
public import FivePointEnergy.Tasks.G6.TightFlatFrame
public import FivePointEnergy.Tasks.G6.TightFrameReplay
import all FivePointEnergy.Tasks.G6.TightFrameReplay
public import FivePointEnergy.Tasks.G6.DiskClip
public import FivePointEnergy.Tasks.G6.PairBatches.BinaryMomentReplay
public import FivePointEnergy.Tasks.G6.RectangularExclusion
public import FivePointEnergy.Tasks.G6.Regional
public import FivePointEnergy.Tasks.G6.Task_G6_2.Upsilon
public import FivePointEnergy.Tasks.G6.WeightedGram
import FivePointEnergy.Tasks.G5.Task_G5_3
import FivePointEnergy.Tasks.G6.Task_G6_2
import FivePointEnergy.Tasks.G6.Task_G6_3
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Cross-potential closed-box replay combining grouped moments, disk clipping,
competing-region exclusion, local analytic cubes, perturbed TBP frames, and
projected frame-determinant bounds. -/

open scoped InnerProductSpace

@[expose] public section

namespace FivePointEnergy.Tasks.G6.Batches.g10Sharp_root0_0133120.ShapeReplay

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6
open FivePointEnergy.Tasks.G6
open FivePointEnergy.Tasks.G6.LocalNormalForm
open FivePointEnergy.Tasks.G6.PairBatches

def ratTangentCofactor : ℕ → ℚ → ℚ → ℚ
  | 0, _, _ => 1
  | n + 1, t, u => u * ratTangentCofactor n t u + ((n : ℚ) + 2) * t ^ (n + 1)

private theorem ratTangentCofactor_cast (n : ℕ) (t u : ℚ) :
    (ratTangentCofactor n t u : ℝ) = tangentCofactor n t u := by
  induction n with
  | zero => simp [ratTangentCofactor, tangentCofactor]
  | succ n ih =>
    simp [ratTangentCofactor, tangentCofactor, ih]

def ratPotentialCofactor (p : PotentialId) (t u : ℚ) : ℚ :=
  match p with
  | .g3 => ratTangentCofactor 1 t u
  | .g4 => ratTangentCofactor 2 t u
  | .g5Flat => ratTangentCofactor 3 t u
  | .g6 => ratTangentCofactor 4 t u
  | .g10Sharp => ratTangentCofactor 8 t u + 13 * ratTangentCofactor 3 t u + 68
  | .g10SharpSharp => ratTangentCofactor 8 t u + 28 * ratTangentCofactor 3 t u + 102

private theorem ratPotentialCofactor_cast (p : PotentialId) (t u : ℚ) :
    (ratPotentialCofactor p t u : ℝ) = potentialCofactor p t u := by
  cases p <;> simp [ratPotentialCofactor, potentialCofactor, ratTangentCofactor_cast]

def ratSlope (p : PotentialId) (b : ℚ) : ℚ :=
  match p with
  | .g3 => 3 * b ^ 2
  | .g4 => 4 * b ^ 3
  | .g5Flat => 5 * b ^ 4 - 25
  | .g6 => 6 * b ^ 5
  | .g10Sharp => 10 * b ^ 9 + 65 * b ^ 4 + 136 * b
  | .g10SharpSharp => 10 * b ^ 9 + 140 * b ^ 4 + 204 * b

private theorem ratSlope_cast (p : PotentialId) (b : ℚ) :
    (ratSlope p b : ℝ) = PairTangent.slope p b := by
  cases p <;> simp [ratSlope, PairTangent.slope]

def quadCoeffs (p : PotentialId) (b : Block) (F η : ℚ) : ℚ × ℚ × ℚ :=
  let r := ringLower b
  let c := crossLower b
  let k₁ := ratPotentialCofactor p 1 r
  let k₂ := ratPotentialCofactor p 2 c
  let Q := ringCentroidUpper b
  let Z := axialUpper b
  let s₀ := ratSlope p 0
  let s₁ := ratSlope p 1
  (4 * s₀ + 8 * k₂ * F,
   s₁ + k₁ * (4 * (1 - η) * F - Q),
   8 * k₂ * (halfLengthSqBounds b).1 - 3 * max 0 (k₁ * (4 * (η⁻¹ - 1) * Z + Q) - s₁))

private theorem quadCoeffs_cast (p : PotentialId) (b : Block) (F η : ℚ) :
    let c := quadCoeffs p b F η
    (c.1 : ℝ) = shapeA p (crossLower b) F ∧
    (c.2.1 : ℝ) = shapeC p (ringLower b) F (ringCentroidUpper b) η ∧
    (c.2.2 : ℝ) = shapeD p (ringLower b) (crossLower b) (halfLengthSqBounds b).1
      (axialUpper b) (ringCentroidUpper b) η := by
  dsimp only [quadCoeffs]
  refine ⟨?_, ?_, ?_⟩
  · simp [shapeA, ratPotentialCofactor_cast, ratSlope_cast]
  · simp [shapeC, ratPotentialCofactor_cast, ratSlope_cast]
  · simp [shapeD, ratPotentialCofactor_cast, ratSlope_cast]

private theorem no_zero_shape_all (p : PotentialId) {b : Block} {x : Configuration}
    (hx : Contains b x) (hd : parametersOf x ∈ p.domain)
    (hs₀ : 0 < (b 0).xlo) (hs₁ : (b 1).yhi < 0) (hs₃ : 0 < (b 3).ylo)
    {s : PoleAxis (point x 0) (point x 2)} {w : E3} {d : ℝ}
    (hc : point x 1 + point x 3 + point x 4 = w + d • s.direction) :
    ‖s.midpoint‖ ≠ 0 ∨ ‖w‖ ≠ 0 ∨ dotSquareSum (point x 1) (point x 3) (point x 4) s.direction ≠ 0 := by
  have hdΩ := Task_G6_4.domain_subset_omegaStar p hd
  obtain ⟨_, _, _, _, _, _, _, hz⟩ := hdΩ
  have hpar := from_cubeCoordinates (show (x 0).2 = 0 from hz)
  have hsigns : 0 < cubeCoordinates x 0 ∧ cubeCoordinates x 2 < 0 ∧ 0 < cubeCoordinates x 6 :=
    ⟨(Rat.cast_pos.mpr hs₀).trans_le (hx 0).1,
      (hx 1).2.2.2.trans_lt (Rat.cast_lt_zero.mpr hs₁),
      (Rat.cast_pos.mpr hs₃).trans_le (hx 3).2.2.1⟩
  have hc₀ := @eq_center_of_zero_shape (cubeCoordinates x) hsigns
  rw [hpar] at hc₀
  by_contra! he
  have hp := hc₀ hc he.1 he.2.1 he.2.2
  exact outside_local_of_domain p hd ⟨tbpCenter, fun _ => by simp, by simpa only [hp] using hpar⟩

def checkShapeAll (p : PotentialId) (b : Block) (φ η : ℚ) : Bool :=
  let F := boxFrame b φ
  let c := quadCoeffs p b F η
  let s₂ := ratSlope p 2
  decide (0 < (b 0).xlo ∧ (b 1).yhi < 0 ∧ 0 < (b 3).ylo ∧
    0 < (halfLengthSqBounds b).1 ∧ 0 < referenceAxisGap b ∧
    0 < φ ∧ φ ≤ 1 ∧ 0 < η ∧ η ≤ 1 ∧ 0 ≤ ringLower b ∧ 0 ≤ crossLower b ∧
    0 < c.1 ∧ 0 < c.2.2 ∧ (2 * s₂) ^ 2 < c.1 * c.2.1)

theorem checkShapeAll_sound {p : PotentialId} {b : Block} {φ η : ℚ}
    (h : checkShapeAll p b φ η = true) : StrictOnBlock p b := by
  obtain ⟨h₀,h₁,h₃,hR,hgap,hφ,hφ₁,hη,hη₁,hr,hc,hA,hD,hAC⟩ := of_decide_eq_true h
  intro x hx hd
  have ha := point_unit x 0
  have hb := point_unit x 2
  have hne : point x 0 ≠ point x 2 := by
    intro heq
    have hp := (base_mem hx 0 2).2
    have hbase : base (point x 0) (point x 2) = 4 := by
      rw [← heq, base, real_inner_self_eq_norm_sq, ha]; norm_num
    rw [hbase] at hp
    have hh : (0 : ℝ) < (halfLengthSqBounds b).1 := Rat.cast_pos.mpr hR
    simp only [halfLengthSqBounds, Rat.cast_sub, Rat.cast_div, Rat.cast_ofNat] at hh
    linarith only [hp, hh]
  let s := PoleAxis.ofUnit ha hb hne
  let v := point x 1 + point x 3 + point x 4
  let d := ⟪v, s.direction⟫_ℝ
  let w := v - d • s.direction
  have hcen := centroid_decomposition v s.direction s.direction_unit
  have hE := referenceAxisError_sound (s := s) hx hgap.le (halfLengthSq_mem hx s).2
  have hM := referenceRingError_sound hx
  have hnorth : point x 4 = (northPole : E3) := rfl
  have hframe (u : E3) (hu : ⟪u, s.direction⟫_ℝ = 0) :
      (boxFrame b φ : ℝ) * ‖u‖ ^ 2 ≤ dotSquareSum (point x 1) (point x 3) (point x 4) u := by
    rw [hnorth]
    have hzero : ‖(northPole : E3) - northPole‖ ^ 2 = 0 := by rw [sub_self, norm_zero, zero_pow (by decide)]
    have hm : ‖point x 1 - (tbp 1 : E3)‖ ^ 2 + ‖point x 3 - (tbp 3 : E3)‖ ^ 2 +
        ‖(northPole : E3) - northPole‖ ^ 2 ≤ (referenceRingError b : ℝ) := by
      rw [hzero, add_zero]; exact hM
    have hu' : ⟪s.direction, u⟫_ℝ = 0 := by simpa only [real_inner_comm s.direction u] using hu
    have hf := ring_frame_of_perturbation tbp_reference.frame (η := (φ : ℝ))
      (Rat.cast_pos.mpr hφ) (by exact_mod_cast hφ₁) hE hm u hu'
    simpa only [boxFrame, Rat.cast_sub, Rat.cast_one, Rat.cast_mul, Rat.cast_div,
      Rat.cast_ofNat, Rat.cast_inv] using hf
  have hsh : ShapeBounds s (point x 1) (point x 3) (point x 4) w d
      (ringLower b) (crossLower b) (boxFrame b φ) (halfLengthSqBounds b).1 (axialUpper b)
      (ringCentroidUpper b) η :=
    ⟨⟨point_unit _ _,point_unit _ _,point_unit _ _⟩, hcen.1, hcen.2, hframe,
      (halfLengthSq_mem hx s).1, axial_le hx s hR, ringCentroid_le hx,
      Rat.cast_nonneg.mpr hr, ringLower_sound hx, Rat.cast_nonneg.mpr hc,
      crossLower_sound hx, Rat.cast_pos.mpr hη, by exact_mod_cast hη₁⟩
  obtain ⟨hA', hC', hD'⟩ := quadCoeffs_cast p b (boxFrame b φ) η
  have hlA : 0 < shapeA p (crossLower b) (boxFrame b φ) := hA' ▸ Rat.cast_pos.mpr hA
  have hlD : 0 < shapeD p (ringLower b) (crossLower b) (halfLengthSqBounds b).1
      (axialUpper b) (ringCentroidUpper b) η := hD' ▸ Rat.cast_pos.mpr hD
  have hs2 : ((ratSlope p 2 : ℚ) : ℝ) = PairTangent.slope p 2 := by simpa using ratSlope_cast p 2
  have hlAC : (2 * PairTangent.slope p 2) ^ 2 <
      shapeA p (crossLower b) (boxFrame b φ) *
        shapeC p (ringLower b) (boxFrame b φ) (ringCentroidUpper b) η := by
    rw [← hA', ← hC', ← hs2]
    exact_mod_cast hAC
  have hlt := groupedEnergy_gt p hsh hlA hlD hlAC (no_zero_shape_all p hx hd h₀ h₁ h₃ hcen.1)
  change energy p.potential tbp < energy p.potential (avatar (parametersOf x))
  rw [energy_eq_groupedEnergy p (avatar (parametersOf x))]
  exact hlt

def checkDetAll (p : PotentialId) (b : Block) (f η : ℚ) : Bool :=
  let c := quadCoeffs p b f η
  let s₂ := ratSlope p 2
  decide (0 < (b 0).xlo ∧ (b 1).yhi < 0 ∧ 0 < (b 3).ylo ∧
    0 < (halfLengthSqBounds b).1 ∧ 0 < η ∧ η ≤ 1 ∧ 0 ≤ ringLower b ∧ 0 ≤ crossLower b ∧
    f ≤ 3/2 ∧ f * (3 - f) ≤ FrameDeterminantBounds.lower b ∧
    0 < c.1 ∧ 0 < c.2.2 ∧ (2 * s₂) ^ 2 < c.1 * c.2.1)

theorem checkDetAll_sound {p : PotentialId} {b : Block} {f η : ℚ}
    (h : checkDetAll p b f η = true) : StrictOnBlock p b := by
  obtain ⟨h₀,h₁,h₃,hR,hη,hη₁,hr,hc,hf,hdet,hA,hD,hAC⟩ := of_decide_eq_true h
  intro x hx hd
  have ha := point_unit x 0
  have hb := point_unit x 2
  have hne : point x 0 ≠ point x 2 := by
    intro heq
    have hp := (base_mem hx 0 2).2
    have hbase : base (point x 0) (point x 2) = 4 := by
      rw [← heq, base, real_inner_self_eq_norm_sq, ha]; norm_num
    rw [hbase] at hp
    have hR' := Rat.cast_pos (K := ℝ).mpr hR
    simp only [halfLengthSqBounds, Rat.cast_sub, Rat.cast_div, Rat.cast_ofNat] at hR'
    linarith only [hp, hR']
  let s := PoleAxis.ofUnit ha hb hne
  let v := point x 1 + point x 3 + point x 4
  let d := ⟪v, s.direction⟫_ℝ
  let w := v - d • s.direction
  have hcen := centroid_decomposition v s.direction s.direction_unit
  have hsh : ShapeBounds s (point x 1) (point x 3) (point x 4) w d
      (ringLower b) (crossLower b) f (halfLengthSqBounds b).1 (axialUpper b)
      (ringCentroidUpper b) η :=
    ⟨⟨point_unit _ _,point_unit _ _,point_unit _ _⟩, hcen.1, hcen.2,
      FrameDeterminantBounds.frame_le hx s hR f hf hdet, (halfLengthSq_mem hx s).1,
      axial_le hx s hR, ringCentroid_le hx, Rat.cast_nonneg.mpr hr, ringLower_sound hx,
      Rat.cast_nonneg.mpr hc, crossLower_sound hx, Rat.cast_pos.mpr hη, by exact_mod_cast hη₁⟩
  obtain ⟨hA', hC', hD'⟩ := quadCoeffs_cast p b f η
  have hlA : 0 < shapeA p (crossLower b) f := hA' ▸ Rat.cast_pos.mpr hA
  have hlD : 0 < shapeD p (ringLower b) (crossLower b) (halfLengthSqBounds b).1
      (axialUpper b) (ringCentroidUpper b) η := hD' ▸ Rat.cast_pos.mpr hD
  have hs2 : ((ratSlope p 2 : ℚ) : ℝ) = PairTangent.slope p 2 := by simpa using ratSlope_cast p 2
  have hlAC : (2 * PairTangent.slope p 2) ^ 2 <
      shapeA p (crossLower b) f * shapeC p (ringLower b) f (ringCentroidUpper b) η := by
    rw [← hA', ← hC', ← hs2]
    exact_mod_cast hAC
  have hlt := groupedEnergy_gt p hsh hlA hlD hlAC (no_zero_shape_all p hx hd h₀ h₁ h₃ hcen.1)
  change energy p.potential tbp < energy p.potential (avatar (parametersOf x))
  rw [energy_eq_groupedEnergy p (avatar (parametersOf x))]
  exact hlt

def padSeg (lo hi targetLen : ℚ) : ℚ × ℚ :=
  if hi - lo < targetLen then
    if 0 ≤ lo then (lo, lo + targetLen) else (hi - targetLen, hi)
  else (lo, hi)

private theorem padSeg_mem {lo hi targetLen : ℚ} {u : ℝ}
    (hlo : (lo : ℝ) ≤ u) (hhi : u ≤ (hi : ℝ)) :
    ((padSeg lo hi targetLen).1 : ℝ) ≤ u ∧ u ≤ ((padSeg lo hi targetLen).2 : ℝ) := by
  unfold padSeg
  split_ifs with hlt h0
  · have hlt' : (hi : ℝ) - (lo : ℝ) < (targetLen : ℝ) := by exact_mod_cast hlt
    simp only [Rat.cast_add]
    exact ⟨hlo, by linarith⟩
  · have hlt' : (hi : ℝ) - (lo : ℝ) < (targetLen : ℝ) := by exact_mod_cast hlt
    simp only [Rat.cast_sub]
    exact ⟨by linarith, hhi⟩
  · exact ⟨hlo, hhi⟩

def squarifyRect (r : Rect) : Rect :=
  let s := max (r.xhi - r.xlo) (r.yhi - r.ylo)
  let x := padSeg r.xlo r.xhi s
  let y := padSeg r.ylo r.yhi s
  ⟨x.1, x.2, y.1, y.2⟩

private theorem squarifyRect_mem {r : Rect} {z : ℝ × ℝ} (hz : r.Contains z) :
    (squarifyRect r).Contains z := by
  obtain ⟨hx0, hx1, hy0, hy1⟩ := hz
  have hx := padSeg_mem (targetLen := max (r.xhi - r.xlo) (r.yhi - r.ylo)) hx0 hx1
  have hy := padSeg_mem (targetLen := max (r.xhi - r.xlo) (r.yhi - r.ylo)) hy0 hy1
  exact ⟨hx.1, hx.2, hy.1, hy.2⟩

def squarify (b : Block) : Block :=
  ![b 0, squarifyRect (b 1), squarifyRect (b 2), squarifyRect (b 3)]

private theorem squarify_strictOnBlock {p : PotentialId} {b : Block}
    (h : StrictOnBlock p (squarify b)) : StrictOnBlock p b := by
  intro x hx hd
  apply h x _ hd
  intro i
  fin_cases i
  · exact hx 0
  · exact squarifyRect_mem (hx 1)
  · exact squarifyRect_mem (hx 2)
  · exact squarifyRect_mem (hx 3)

inductive Bound
  | exclude (code : ℕ)
  | upsilon
  | empty
  | cube
  | regional
  | energyLeaf
  | firstMoment (contact : ℚ)
  | secondMoment (contact : ℚ)
  | grouped (p q adjacent : ℚ)
  | shape (φ η : ℚ)
  | determinant (f η : ℚ)
  | weightedGram (w₀ w₁ w₂ w₃ w₄ : ℚ)

def Bound.check (p : PotentialId) (b : Block) : Bound → Bool
  | .exclude k => RectangularExclusion.check k b
  | .upsilon => match p with
    | .g10Sharp => inUpsilon b
    | _ => false
  | .empty => TightFrameReplay.empty b
  | .cube => LocalNormalForm.checkAnalyticCube p b
  | .regional => Regional.check p b
  | .energyLeaf => packedLeafCheck referenceLeafCheck p 11 (squarify b)
  | .firstMoment t => TightPairMoments.checkAt .first p b t
  | .secondMoment t => match p with
    | .g5Flat => TightFlatFrame.check b t
    | _ => TightFrameReplay.checkAt p b t
  | .grouped n₁ n₂ adj => GroupedOppositeBound.check p b n₁ n₂ adj
  | .shape φ η => checkShapeAll p b φ η
  | .determinant f η => checkDetAll p b f η
  | .weightedGram w₀ w₁ w₂ w₃ w₄ => WeightedGram.check p b ![w₀, w₁, w₂, w₃, w₄]

private theorem bound_sound {p : PotentialId} (b : Block) (c : Bound) (h : c.check p b = true) :
    StrictOnBlock p b := by
  cases c with
  | exclude => exact RectangularExclusion.sound h
  | upsilon =>
    cases p
    case g10Sharp =>
      intro x hx hdom
      exact (hdom.2 (.inr (Task_G6_2.Upsilon.upsilonInclusion_sound b x h hx hdom.1))).elim
    all_goals exact absurd h Bool.false_ne_true
  | empty => exact TightFrameReplay.empty_sound h
  | cube => exact LocalNormalForm.checkAnalyticCube_sound h
  | regional => exact Regional.sound p h
  | energyLeaf =>
    exact squarify_strictOnBlock
      (Task_G6_4.packedLeafCheck_sound Task_G6_2.proof FivePointEnergy.Tasks.G5.Task_G5_3.proof
        Task_G6_3.referenceLeaf_sound (k := 11) h)
  | firstMoment => exact TightPairMoments.soundAt .first p h
  | secondMoment =>
    cases p
    case g5Flat => exact TightFlatFrame.sound h
    all_goals exact TightFrameReplay.soundAt _ h
  | grouped => exact GroupedOppositeBound.sound p h
  | shape => exact checkShapeAll_sound h
  | determinant => exact checkDetAll_sound h
  | weightedGram => exact WeightedGram.sound p h

inductive Certificate
  | split (axis : Fin 7) (lower upper : Certificate)
  | leaf (disk : Bool) (bound : Bound)

def check (p : PotentialId) (b : Block) : Certificate → Bool
  | .split a l r => check p (BinaryMomentReplay.child b a false) l &&
      check p (BinaryMomentReplay.child b a true) r
  | .leaf disk c => c.check p (OmegaClip.clip (if disk then DiskClip.clip b else b))

theorem sound {p : PotentialId} (b : Block) (c : Certificate) (h : check p b c = true) :
    StrictOnBlock p b := by
  induction c generalizing b with
  | split a l r ihl ihr =>
    simp only [check, Bool.and_eq_true] at h
    exact BinaryMomentReplay.strictOnBlock_of_split a (ihl _ h.1) (ihr _ h.2)
  | leaf disk c =>
    cases disk
    · exact OmegaClip.strictOnBlock (bound_sound _ _ h)
    · exact DiskClip.strictOnBlock (OmegaClip.strictOnBlock (bound_sound _ _ h))

end FivePointEnergy.Tasks.G6.Batches.g10Sharp_root0_0133120.ShapeReplay
