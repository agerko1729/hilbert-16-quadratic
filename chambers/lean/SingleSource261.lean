import HyperNear261

/-! The single real angular direction with positive leading
degree in rectangular coordinates. On the upper half-plane
the leftmost real root has positive index. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Single
open Chambers.Affine Chart
variable {f : Coeff} {x : ℝ} {p : Plane}

structure Model (f : Coeff) : Prop where
  mem : f ∈ U
  rect : Rect f
  k : 0 < f 3
  k' : f 3 < 1
  c : f 5 < 0
  a : 0 < f 6
  angular : ∀ v : Plane, 0 < v.2 → 0 < ang f v
  finite : ∀ p, vel f p = 0 → 0 < det f p → 0 < tr f p

theorem quartic_cont (f : Coeff) : Continuous (quartic f) := by unfold quartic; fun_prop

theorem quartic_rate (f : Coeff) (x : ℝ) : HasDerivAt (quartic f) (derivQ f x) x := by
  have h := hasDerivAt_id' x
  exact ((((((h.pow 4).const_mul (f 3)).add ((h.pow 3).const_mul (f 1))).add
    ((h.pow 2).const_mul (f 0-f 4*f 6))).sub (h.const_mul (f 2*f 6))).add_const
      (f 5*(f 6)^2)).congr_deriv (by simp [derivQ]; ring)

theorem Model.beyond (h : Model f) (x : ℝ) : ∃ y < x, 0 < quartic f y := by
  let P := fun t : ℝ => f 3-f 1*t+(f 0-f 4*f 6)*t^2+f 2*f 6*t^3+f 5*(f 6)^2*t^4
  have hc : Continuous P := by unfold P; fun_prop
  have he : 0 < P 0 := by simpa [P] using h.k
  have hx : ∀ᶠ t in 𝓝 (0:ℝ), -1 < x*t :=
    continuousAt_const.eventually_lt (continuousAt_const.mul continuousAt_id) (by simp)
  have hp : ∀ᶠ t in 𝓝 (0:ℝ), 0 < P t := continuousAt_const.eventually_lt hc.continuousAt he
  obtain ⟨t,ht,ha,hb⟩ := (eventually_mem_nhdsWithin.and
    ((hx.and hp).filter_mono (nhdsWithin_le_nhds (s:=Ioi 0)))).exists
  change 0 < t at ht
  refine ⟨-1/t,(div_lt_iff₀ ht).mpr ha,?_⟩
  rw [show quartic f (-1/t) = P t/t^4 by unfold quartic P; field_simp; ring]
  exact div_pos hb (pow_pos ht _)

structure First (f : Coeff) (p : Plane) : Prop where
  source : p ∈ Zeros.sources f
  west : p.1 < 0
  above : 0 < p.2
  before : ∀ x < p.1, 0 < quartic f x

theorem Model.first (h : Model f) : ∃ p, First f p := by
  have ht : quartic f 0 < 0 := by
    simpa [quartic] using mul_neg_of_neg_of_pos h.c (sq_pos_of_pos h.a)
  have he : ∃ p ∈ zeros f, p.1 < 0 := by
    obtain ⟨a,ha,hp⟩ := h.beyond 0
    obtain ⟨x,hx,he⟩ := intermediate_value_Icc' ha.le (quartic_cont f).continuousOn ⟨ht.le,hp.le⟩
    have hn := hx.2.lt_of_ne (fun he' => ht.ne (he' ▸ he))
    exact ⟨pt (f 6) x,(h.rect.root hn.ne).mpr he,hn⟩
  obtain ⟨q,hq,hq'⟩ := he
  have hc := (Zeros.finite (regular_of_mem h.mem) (simple_of_mem h.mem)).isCompact
  obtain ⟨p,hp,hmin⟩ := hc.exists_isMinOn ⟨q,hq⟩ continuous_fst.continuousOn
  have hx : p.1 < 0 := (hmin hq).trans_lt hq'
  have hy : 0 < p.2 := pos_of_mul_neg_right ((h.rect.xy hp).trans_lt (neg_neg_of_pos h.a)) hx.le
  have hb (x : ℝ) (hxp : x < p.1) : 0 < quartic f x := by
    by_contra! hh
    obtain ⟨y,hy,hy'⟩ := h.beyond x
    obtain ⟨z,hz,he⟩ := intermediate_value_Icc' hy.le (quartic_cont f).continuousOn ⟨hh,hy'.le⟩
    have hm := hz.2.trans_lt hxp
    exact hm.not_ge (hmin ((h.rect.root (hm.trans hx).ne).mpr he))
  have hh := (h.rect.point hp h.a.ne').2
  have hv := (h.rect.root hx.ne).mp (hh ▸ hp)
  have hd := h.rect.determinant hx.ne hv
  rw [←hh] at hd
  have hdet : 0 < det f p := by
    rcases lt_or_gt_of_ne (simple_of_mem h.mem _ hp) with hn|hn
    swap; exact hn
    have hr : 0 < deriv (quartic f) p.1 := by rw [(quartic_rate _ _).deriv,←hd]; exact mul_pos_of_neg_of_neg hx hn
    obtain ⟨z,hz,ht⟩ := (eventually_mem_nhdsWithin.and (Wheel.rising_sign hr hv).2).exists
    exact ((hb z hz).not_gt ht).elim
  exact ⟨p,⟨hp,hdet,h.finite _ hp hdet⟩,hx,hy,hb⟩

end Chambers.Single
