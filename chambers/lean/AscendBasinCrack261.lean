import AscendBasinComparison261

/-! A positive quadratic cofactors the double collision
on the entire closed passive strip. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin
open FourCycles (Params)
open FourCycles.Confinement (c₁ c₂ slope)
variable {p : Params} {v w x : ℝ} {m : Plane}

def well (p : Params) (z : ℝ) :=
  p.C*z^4-p.e*z^3+(p.j-p.A*p.t)*z^2-c₁ p*z+c₂ p

def cover (p : Params) (v z : ℝ) :=
  p.C*v^3*z^2+(2*c₂ p-c₁ p*v)*z+c₂ p*v

theorem well_val (p : Params) {z : ℝ} (h : 0<z) : well p z=z^2*p.R (-z) := by
  rw [p.R_expand (neg_ne_zero.mpr h.ne')]
  unfold well c₁ c₂
  field_simp;ring

theorem Crash.vanish (g : Crash p v) : well p v=0 := by rw [well_val p g.low,g.zero,mul_zero]
theorem Crash.crit (g : Crash p v) : 2*c₂ p-c₁ p*v=(2*p.C*v-p.e)*v^3 := by
  have he : v^3*slope p (-v)=2*c₂ p-c₁ p*v-(2*p.C*v-p.e)*v^3 := by
    unfold FourCycles.Confinement.slope
    have := g.low
    field_simp;ring
  rw [g.flat,mul_zero] at he
  exact sub_eq_zero.mp he.symm

theorem Crash.factor (g : Crash p v) (z : ℝ) :
    v^3*well p z=(z-v)^2*cover p v z := by
  have he := g.vanish
  unfold well at he ⊢
  unfold cover
  linear_combination v*z^2*he-z^2*(z-v)*g.crit

theorem Area.cover (h : Area p) (g : Crash p v) (hz : x∈Icc 0 1) : 0<Basin.cover p v x := by
  have hv := g.low
  have hk : 0<c₂ p := mul_pos (mul_pos g.positive (sq_pos_of_pos h.pos)) (sq_pos_of_pos h.t_pos)
  rcases le_or_gt 0 p.C with hc|hc
  · have he : 0<2*p.C*v-p.e := by
      linarith only [h.force_end,mul_nonneg hc h.pos.le,mul_nonneg hc g.low.le]
    unfold Basin.cover
    rw [g.crit]
    have := hz.1
    positivity
  have h₁ : 0<Basin.cover p v 1 := by
    have hr := g.factor 1
    rw [well_val p zero_lt_one,one_pow,one_mul] at hr
    exact pos_of_mul_pos_right (hr ▸ mul_pos (pow_pos g.low 3) h.R_one) (sq_nonneg _)
  have h₀ : 0<Basin.cover p v 0 := by simp [Basin.cover,mul_pos hk hv]
  have he : Basin.cover p v x=(1-x)*Basin.cover p v 0+x*Basin.cover p v 1+
      (-p.C)*v^3*x*(1-x) := by unfold Basin.cover;ring
  rw [he]
  have := neg_pos.mpr hc
  have := hz.1
  have := sub_nonneg.mpr hz.2
  rcases hz.2.eq_or_lt with rfl|hx
  · simpa using h₁
  have := sub_pos.mpr hx
  positivity

theorem Crash.only (g : Crash p v) (h : Area p) (hz : x∈Icc 0 1) (he : x≠v) : 0<well p x :=
  pos_of_mul_pos_right ((g.factor x).symm ▸ mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr he))
    (h.cover g hz)) (pow_pos g.low 3).le

def side (p : Params) (b : Bool) : Prop :=
  if b then ∀ z∈Icc 0 1,0<well p z else ∃ z∈Icc 0 1,well p z<0

theorem Area.open_side (h : Area p) {b : Bool} (he : p.field.eval m=0) (hy : 0<m.2)
    (hd : 0<p.field.det m) (hs : side p b) : SimpleZeros (Bautin.model p) := by
  by_contra hn
  obtain ⟨v,g⟩ := h.crash he hy hd hn
  cases b
  · obtain ⟨z,hz,ht⟩ := hs
    by_cases e : z=v
    · rw [e,g.vanish] at ht;exact ht.false
    exact ht.not_ge (g.only h hz e).le
  exact (hs v ⟨g.low.le,g.high.le⟩).ne' g.vanish

theorem Area.choose_side (h : Area p) (hq : 0<p.q) (hs : SimpleZeros (Bautin.model p)) :
    ∃ b,side p b := by
  by_cases ht : side p false
  · exact ⟨false,ht⟩
  change ¬∃ z∈Icc 0 1,well p z<0 at ht
  push Not at ht
  refine ⟨true,fun z hz => lt_of_le_of_ne (ht z hz) ?_⟩
  intro he
  have hv : 0<z := hz.1.lt_of_ne fun e => by
    rw [←e] at he
    have hh := h.pos
    have hk := h.t_pos
    have : 0<well p 0 := by simp [well,c₂];positivity
    exact this.ne he
  have hj : z<1 := hz.2.lt_of_ne fun e => by
    rw [e,well_val p zero_lt_one,one_pow,one_mul] at he
    exact h.R_one.ne he
  rw [well_val p hv] at he
  have hr : p.R (-z)=0 := (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ hv.ne')
  have hm : IsLocalMin p.R (-z) := by
    filter_upwards [Ioo_mem_nhds (neg_lt_neg hj) (neg_neg_of_pos hv)] with x hx
    have hh := ht (-x) ⟨by linarith only [hx.2],by linarith only [hx.1]⟩
    rw [well_val p (neg_pos.mpr hx.2),neg_neg] at hh
    rw [hr]
    exact nonneg_of_mul_nonneg_right hh (sq_pos_of_pos (neg_pos.mpr hx.2))
  have hb : slope p (-z)=0 :=
    (FourCycles.Confinement.slope_deriv p (neg_ne_zero.mpr hv.ne')).deriv.symm.trans hm.deriv_eq_zero
  let a := (p.xNull (-z),-z)
  have hx : p.field.eval a=0 := by rw [show a=(p.xNull (-z),-z) from rfl,p.field_nullcline (neg_ne_zero.mpr hv.ne'),hr];rfl
  apply hs a (by rw [←evalu];exact hx)
  rw [←field_det,model_field,(axis_zero h hx).2.2.2.1,hb,mul_zero]

end Chambers.Ascend.Basin