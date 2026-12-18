import LocalRim261

/-! A comparison against one locally parameterized orbit arc.
No uniform upper bound on radial distance is required. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Wheel.Face
open Chambers.Affine
variable (B : Face) {f g : Coeff} {K : Set Plane} {R : ℝ → ℝ} {z : ℝ → Space} {s t : ℝ}

def extent (R : ℝ → ℝ) (z : ℝ → Space) (t : ℝ) :=
  B.X (affine (z t))-R (B.u (affine (z t)))

def scaleRate (R : ℝ → ℝ) (f g : Coeff) (z : ℝ → Space) (t : ℝ) :=
  let F := B.F f
  let x := B.X (affine (z t))
  let r := B.u (affine (z t))
  (z t).2 * (Polar.A F r + (x+R r)*Polar.P F r-B.tangent g r (R r)*Polar.H F r)

def strip (g : Coeff) (K : Set Plane) (R : ℝ → ℝ) (z : ℝ → Space) (t : ℝ) :=
  0 < (z t).2 ∧ 0 < B.X (affine (z t)) ∧ B.Piece g K R (B.u (affine (z t)))

theorem continuous_rate (hz : Trajectory f z) (hp : B.strip g K R z t) :
    ContinuousAt (B.scaleRate R f g z) t := by
  let x := B.X ∘ affine ∘ z
  let r := B.u ∘ affine ∘ z
  let v := R ∘ r
  have h₀ := (hz.affine_rate hp.1.ne').continuousAt
  have hX : ContinuousAt x t := B.cont_x.continuousAt.comp h₀
  have hu : ContinuousAt r t := (B.cont_u hp.2.1.ne').comp (f:=affine ∘ z) h₀
  have hv : ContinuousAt v t := hp.2.2.2.2.2.continuousAt.comp (f:=r) hu
  have hS : ContinuousAt (fun t => B.tangent g (r t) (v t)) t := by
    have hn : B.angular g (v t) (r t) ≠ 0 := hp.2.2.2.2.1.ne'
    unfold tangent growth angular Polar.A Polar.P Polar.rate Polar.K Polar.H Polar.A Polar.P Polar.B Polar.Q
    fun_prop (disch := exact hn)
  have hP : Continuous (Polar.P (B.F f)) := by unfold Polar.P; fun_prop
  have hH : Continuous (Polar.H (B.F f)) := by unfold Polar.H Polar.Q Polar.P; fun_prop
  have hA : Continuous (Polar.A (B.F f)) := by unfold Polar.A; fun_prop
  exact hz.cont.snd.continuousAt.mul (((hA.continuousAt.comp hu).add
    ((hX.add hv).mul (hP.continuousAt.comp hu))).sub (hS.mul (hH.continuousAt.comp hu)))

theorem upper_rate (hf : Rotor f) (hg : Rotor g) (hin : ∀ q ∈ K, 0 ≤ wedge (vel g q) (vel f q))
    (hz : Trajectory f z) (hp : B.strip g K R z t) :
    ∃ v, HasDerivAt (B.extent R z) v t ∧ v ≤ B.scaleRate R f g z t*B.extent R z t := by
  obtain ⟨hw,hx,hr,hq,ha,hd⟩ := hp
  obtain ⟨he₁,he₂⟩ := B.rates hf hz hw hx
  let r := B.u (affine (z t))
  let m := R r
  let v := B.scaleRate R f g z t*B.extent R z t+
    (z t).2*(m*B.growth f m r-B.tangent g r m*B.angular f m r)
  refine ⟨v,(he₁.sub (hd.comp t he₂)).congr_deriv ?_,add_le_of_nonpos_right
    (mul_nonpos_of_nonneg_of_nonpos hw.le (sub_nonpos.mpr ?_))⟩
  · simp only [v,scaleRate,extent,m,r,comp_apply,growth,angular,Polar.rate]; ring
  change m*B.growth f m r ≤ B.tangent g r m*B.angular f m r
  rw [tangent,div_mul_eq_mul_div,le_div_iff₀ ha]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (B.inward hf hg hr (hin _ hq)) hr.le

theorem inner_neg (h : B.strip g K R z t) (hi : affine (z t) ∈ inner K) :
    B.extent R z t < 0 := by
  obtain ⟨_,hx,hr,hp,_,_⟩ := h
  apply sub_neg.mpr
  apply (div_lt_one hr).mp
  apply inner_lt hp
  rw [←B.ratio_eq hr.ne',←B.coords hx.ne']
  exact hi

theorem no_contact (hf : Rotor f) (hg : Rotor g) (hin : ∀ q ∈ K, 0 ≤ wedge (vel g q) (vel f q))
    (hz : Trajectory f z) (hw : 0 < (z t).2) (he : affine (z t) = B.e)
    (hs : 0 < spin g B.e) (hK : localArc g K B.e)
    (hst : s < t) (hi : ∀ u ∈ Ico s t, affine (z u) ∈ inner K) : False := by
  obtain ⟨R,hr,hR⟩ := B.piece hg hs hK
  have he' : B.point 0 1 = B.e := B.mid
  have hx : B.X (affine (z t)) = 1 := by rw [he,←he',x_point]
  have hu : B.u (affine (z t)) = 0 := by rw [he,←he',u_point _ one_ne_zero]
  have hpos : 0 < B.X (affine (z t)) := hx.symm ▸ zero_lt_one
  have hp : ∀ᶠ u in 𝓝 t, B.strip g K R z u := by
    have h₀ := (hz.affine_rate hw.ne').continuousAt
    have ha := B.cont_x.continuousAt.comp h₀
    have hb := (B.cont_u hpos.ne').comp (f:=affine ∘ z) h₀
    have hc : ∀ᶠ v in 𝓝 (B.u (affine (z t))), B.Piece g K R v := by rwa [hu]
    filter_upwards [continuousAt_const.eventually_lt ha hpos,hb.tendsto.eventually hc] with u ha hb
    exact ⟨hz.height_pos hw u,ha,hb⟩
  obtain ⟨a,b,hab,hb⟩ := mem_nhds_iff_exists_Ioo_subset.mp hp
  obtain ⟨c,hc,hc'⟩ := exists_between (max_lt hst hab.1)
  have hs' : s < c := (le_max_left _ _).trans_lt hc
  have ha : a < c := (le_max_right _ _).trans_lt hc
  have hw' (u : ℝ) (hu : u ∈ Icc c t) := hb ⟨ha.trans_le hu.1,hu.2.trans_lt hab.2⟩
  obtain ⟨k,hk,he⟩ := weighted (v:=B.extent R z) hc'.le
    (fun t ht => (B.continuous_rate hz (hw' t ht)).continuousWithinAt)
    (fun t ht => B.upper_rate hf hg hin hz (hw' t ht))
  have hh := he.trans_lt (mul_neg_of_pos_of_neg hk (B.inner_neg (hw' c ⟨le_rfl,hc'.le⟩)
    (hi c ⟨hs'.le,hc'⟩)))
  rw [extent,hx,hu,hr,sub_self] at hh
  exact lt_irrefl _ hh

end Chambers.Wheel.Face
