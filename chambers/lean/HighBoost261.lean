import HighCandidate261

/-! With equal quadratic parts, the normal component of the
later field can be added to the earlier one to make the
comparison strict at infinity without spoiling the finite sign. -/
open Filter Set
open scoped Topology
noncomputable section
namespace Chambers.Chart.Pair
open Chambers.Affine Wheel
variable {f g : Coeff} {p : Plane} {K : Set Plane}

theorem Free.join (h : Free f) (hj : JoinedIn U f g) : Free g :=
  ⟨hj.target_mem,(noOrbit_eq (mk_eq_of_joined hj.joined_subtype)).mp h.2⟩

theorem all_fixed (hj : JoinedIn U f g) (h : zeros f ⊆ zeros g) : zeros f = zeros g := by
  have he := profile_eq (mk_eq_of_joined hj.joined_subtype)
  change profile f = profile g at he
  simp only [profile,Zeros.counts,Prod.mk.injEq] at he
  have hh := Zeros.split_count hj.source_mem
  have ht := Zeros.split_count hj.target_mem
  exact eq_of_subset_of_ncard_le h (by omega) (Zeros.finite (regular_of_mem hj.target_mem) (simple_of_mem hj.target_mem))

def Same (f g : Coeff) := ∀ v, hom f v 0 = hom g v 0

theorem Same.ang (h : Same f g) (v : Plane) : Chambers.ang f v = Chambers.ang g v := by
  unfold Chambers.ang; rw [h]
theorem Same.rad (h : Same f g) (v : Plane) : radial f (v,0) = radial g (v,0) := by
  unfold radial;dsimp only;rw [h]
theorem Same.separated (h : Same f g) (hg : Separated g) : Separated f := by
  intro v w hv hw ht hs
  rw [h.ang] at hv hw
  rw [h.rad,h.rad] at ht
  exact hg _ _ hv hw ht hs

def tip (f g : Coeff) (t : ℝ) := f+(Tilt.move g t-g)
theorem tip_motion (t : ℝ) (v : Plane) (z : ℝ) : hom (tip f g t) v z =
    ((hom f v z).1+t*(hom g v z).2,(hom f v z).2) := by
  have he : hom (tip f g t) v z = hom f v z + hom (Tilt.move g t) v z - hom g v z := by
    ext <;> simp [tip,hom] <;> ring
  rw [he,Tilt.move,SaddleForm.left_spec]
  ext <;> simp [act,Tilt.matrix];ring

theorem tip_same (h : Same f g) (t : ℝ) : Same (tip f g t) (Tilt.move g t) := by
  intro v;rw [tip_motion,h,Tilt.move,SaddleForm.left_spec]
  ext <;> simp [act,Tilt.matrix]

theorem tip_turn (t : ℝ) (v : Plane) (z : ℝ) :
    wedge (hom g v z) (hom (tip f g t) v z) =
      wedge (hom g v z) (hom f v z)-t*(hom g v z).2^2 := by
  rw [tip_motion];unfold wedge;ring

theorem nearby {F : ℝ → Coeff} (hc : Continuous F) {b : ℝ} (h : F b ∈ U) :
    ∀ᶠ x in 𝓝 b, JoinedIn U (F b) (F x) := by
  obtain ⟨l,r,⟨hl,hr⟩,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hc.continuousAt.preimage_mem_nhds (open_U.mem_nhds h))
  filter_upwards [Ioo_mem_nhds hl hr] with t ht
  rcases le_total b t with he|he
  · exact Twin.interval hc he (fun _ hu => hs ⟨hl.trans_le hu.1,hu.2.trans_lt ht.2⟩)
  exact (Twin.interval hc he (fun _ hu => hs ⟨ht.1.trans_le hu.1,hu.2.trans_lt hr⟩)).symm

theorem boosted (h : AxisWeb g p K) (hf : Free f) (hr : Rect g) (ha : 1 < g 3) (hb : g 5 < 0)
    (hs : Same f g) (he : zeros f = zeros g)
    (hp : 0 < tr g p) (htr : 0 < tr f p) (hd : 0 < det f p)
    (hi : ∀ q ∈ Star p K, 0 ≤ (jac g p).1.2*wedge (vel g q) (vel f q)) : False := by
  let i := (jac g p).1.2
  have hi' : i ≠ 0 := left_ne_zero_of_mul h.focus.offdiag.ne
  let F := fun t : ℝ => tip f g (-i*t)
  have hc : Continuous F := continuous_const.add (((Tilt.cont g).comp
    (continuous_const.mul continuous_id)).sub continuous_const)
  have h₀ : F 0 = f := by simp [F,tip,Tilt.stationary]
  have hnear : ∀ᶠ t in 𝓝 (0:ℝ), JoinedIn U f (F t) ∧ 0 < tr (F t) p ∧ 0 < det (F t) p := by
    have h₁ : Continuous (fun t => tr (F t) p) := by unfold tr;fun_prop
    have h₂ : Continuous (fun t => det (F t) p) := by unfold det;fun_prop
    have hj := nearby hc (b:=0) (by rw [h₀];exact hf.1)
    rw [h₀] at hj
    exact hj.and ((continuousAt_const.eventually_lt h₁.continuousAt (by simpa [h₀] using htr)).and
      (continuousAt_const.eventually_lt h₂.continuousAt (by simpa [h₀] using hd)))
  obtain ⟨t,ht,hj,ht',hd'⟩ := (eventually_mem_nhdsWithin.and (hnear.filter_mono (nhdsWithin_le_nhds (s:=Ioi 0)))).exists
  let u := -i*t
  let g' := Tilt.move g u
  have hj' := hf.join hj
  have hs' : Same (F t) g' := tip_same hs _
  have he' : zeros (F t) = zeros g := by
    refine (all_fixed hj ?_).symm.trans he
    intro q hq
    have h₁ : hom f q 1 = 0 := hq
    have h₂ : hom g q 1 = 0 := he.subset hq
    change hom (tip f g _) q 1 = 0
    simp [tip_motion,h₁,h₂]
  have hu : 0 < i^2*t := mul_pos (sq_pos_of_ne_zero hi') ht
  have hform : Form g' := Tilt.form ⟨hr,.inr ⟨ha,hb⟩⟩ u
  have h3 : 1 < g' 3 := by unfold g';rw [Tilt.spec hr];exact ha
  have h5 : g' 5 < 0 := by unfold g';rw [Tilt.spec hr];exact hb
  refine h.source_local hj'.1 hj'.2 (he'.superset h.zero) (fun q _ hq => he'.subset hq)
    ht' hd' hp ?_ (hs'.separated (Tilt.separated hform.1 h3 h5)) ?_
  · intro q hq
    have he := hi _ hq
    unfold vel F;rw [tip_turn]
    change 0 ≤ i*_ at he ⊢
    unfold vel at he
    linarith only [he,mul_nonneg hu.le (sq_nonneg (hom g q 1).2)]
  intro v hv hy
  rw [hs'.ang] at hv
  have hv' := (Tilt.oblique hform.1 hv hy).1
  have hx : v.1 ≠ 0 := by intro he;simp [he,hy,h5.ne] at hv'
  have hn : (hom g v 0).2 ≠ 0 := by
    simpa [hom,hr.2.2.1,hr.2.2.2.1,hr.2.2.2.2] using mul_ne_zero hx hy
  unfold F;rw [tip_turn,hs,show wedge (hom g v 0) (hom g v 0) = 0 by unfold wedge;ring]
  change 0 < (tr g p*i)*_
  linarith only [mul_pos hp (mul_pos hu (sq_pos_of_ne_zero hn))]

end Chambers.Chart.Pair
