import WheelCompare261

/-! A positive trace field cannot have a nonrotating derivative
when its ordering against a counterclockwise source holds on
a neighborhood of the common equilibrium. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine
variable {f g : Coeff} {A : Matrix2} {p : Plane}

theorem dilation (hf : vel f 0 = 0) (s : ℝ) (p : Plane) :
    vel f (s • p) = s • (act (jac f 0) p + s • hom f p 0) := by
  have ha := congrArg Prod.fst hf
  have hb := congrArg Prod.snd hf
  simp [vel,hom] at ha hb
  ext <;> simp [vel,hom,act,jac,ha,hb] <;> ring

theorem inward_linear (hf : vel f 0 = 0) (hg : vel g 0 = 0)
    (hi : ∀ᶠ p in 𝓝 (0:Plane), 0 ≤ wedge (vel g p) (vel f p)) (p : Plane) :
    0 ≤ wedge (act (jac g 0) p) (act (jac f 0) p) := by
  let F := fun s : ℝ => wedge (act (jac g 0) p+s • hom g p 0) (act (jac f 0) p+s • hom f p 0)
  have hc : Continuous F := by unfold F wedge; fun_prop
  have hl : Tendsto (fun s : ℝ => s • p) (𝓝[>] 0) (𝓝 0) := by
    have hd : Continuous (fun s : ℝ => s • p) := by fun_prop
    simpa using (hd.tendsto 0).mono_left (nhdsWithin_le_nhds (s:= Ioi 0))
  have h₀ : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 ≤ F s := by
    filter_upwards [eventually_mem_nhdsWithin,hl.eventually hi] with s hs he
    rw [dilation hf,dilation hg] at he
    apply nonneg_of_mul_nonneg_right _ (sq_pos_of_pos (show 0 < s from hs))
    have h (v w : Plane) : wedge (s • v) (s • w) = s^2*wedge v w := by simp [wedge]; ring
    rwa [h] at he
  simpa [F] using ge_of_tendsto ((hc.tendsto 0).mono_left nhdsWithin_le_nhds) h₀

def stretch (A : Matrix2) (v : Plane) : ℝ := v.1*(act A v).1+v.2*(act A v).2

theorem stretch_total (A : Matrix2) (v : Plane) :
    stretch A v+stretch A (perp v) = trace A*Affine.sq v := by
  simp [stretch,perp,trace,act,Affine.sq]; ring

theorem eigen_positive (ht : 0 < trace A) (hd : 0 < determinant A)
    (hn : p ≠ 0) {r : ℝ} (he : act A p = r • p) : 0 < r := by
  have hs : stretch A p = r*Affine.sq p := by simp [stretch,he,Affine.sq]; ring
  have hl := stretch_total A p
  rw [hs] at hl
  have hk := act_wedge A p (perp p)
  rw [he,show wedge p (perp p) = Affine.sq p by simp [wedge,perp,Affine.sq]; ring,
    show wedge (r • p) (act A (perp p)) = r*stretch A (perp p) by simp [wedge,stretch,perp]; ring] at hk
  by_contra! h
  have hu : 0 < stretch A (perp p) := by
    linarith only [hl,mul_pos ht (sq_pos hn),mul_nonpos_of_nonpos_of_nonneg h (sq_pos hn).le]
  linarith only [hk,mul_pos hd (sq_pos hn),mul_nonpos_of_nonpos_of_nonneg h hu.le]

theorem common_stretch {A B : Matrix2} (ha : 0 < trace A) (hb : 0 < trace B) :
    ∃ p ≠ (0:Plane), 0 < stretch A p ∧ 0 < stretch B p := by
  let v := fun s : ℝ => (1-s,s)
  let P := fun s => stretch A (v s)-stretch A (perp (v s))
  have hc : Continuous P := by unfold P stretch act v perp; fun_prop
  have he : P 1 = -P 0 := by simp [P,stretch,act,v,perp]
  obtain ⟨s,_,hs⟩ : (0:ℝ) ∈ P '' Icc 0 1 := by
    rcases le_total (P 0) 0 with h|h
    · exact intermediate_value_Icc zero_le_one hc.continuousOn ⟨h,by linarith⟩
    exact intermediate_value_Icc' zero_le_one hc.continuousOn ⟨by linarith,h⟩
  let p := v s
  have hne : p ≠ 0 := by
    intro h
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    change 1-s = 0 at hx
    change s = 0 at hy
    linarith
  have hn' : perp p ≠ 0 := by
    intro h
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    exact hne (Prod.ext hy (neg_eq_zero.mp hx))
  change stretch A p-stretch A (perp p) = 0 at hs
  have ht := stretch_total A p
  have hu := mul_pos ha (sq_pos hne)
  by_cases hp : 0 < stretch B p
  · exact ⟨p,hne,by linarith only [hs,ht,hu],hp⟩
  exact ⟨perp p,hn',by linarith only [hs,ht,hu],by
    linarith only [stretch_total B p,mul_pos hb (sq_pos hne),hp]⟩

theorem inward_rotor (hg : Rotor g) (hs : 0 < tr g 0) (hf : vel f 0 = 0)
    (hd : 0 < det f 0) (ht : 0 < tr f 0)
    (hi : ∀ᶠ p in 𝓝 (0:Plane), 0 ≤ wedge (vel g p) (vel f p)) : Rotor f := by
  have hw := inward_linear hf hg.base hi
  have hA : 0 < trace (jac f 0) := ht
  have hB : 0 < trace (jac g 0) := hs
  have hr : Node.Focus (jac f 0) := by
    rw [Node.Focus,trace_jac,determinant_jac]
    by_contra! hh
    obtain ⟨v,hv,he⟩ := Collar.eigen hh
    obtain ⟨r,hv'⟩ := Equator.proportional hv he
    have hp := eigen_positive hA (by rwa [determinant_jac]) hv hv'
    have hx := hw v
    rw [hv',show wedge (act (jac g 0) v) (r • v) = -(r*initial g v)
      by simp [initial,wedge]; ring] at hx
    exact (neg_neg_of_pos (mul_pos hp (hg.rot v hv))).not_ge hx
  obtain ⟨v,hv,ha,hb⟩ := common_stretch hA hB
  have hz : 0 < initial f v := by
    have hx := mul_nonneg (sq_pos hv).le (hw v)
    have he : Affine.sq v*wedge (act (jac g 0) v) (act (jac f 0) v) =
        stretch (jac g 0) v*initial f v-stretch (jac f 0) v*initial g v := by
      unfold stretch initial Affine.sq wedge
      ring
    rw [he] at hx
    exact pos_of_mul_pos_right (by linarith only [hx,mul_pos ha (hg.rot v hv)]) hb.le
  have ht' := pos_of_mul_pos_left (hr.sign hv) hz.le
  exact ⟨hf,fun p hp => pos_of_mul_pos_right (hr.sign hp) ht'.le⟩

end Chambers.Wheel
