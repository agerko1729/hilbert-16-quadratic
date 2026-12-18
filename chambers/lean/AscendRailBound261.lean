import AscendPocketDark261

/-! Dual occupation imposes a closed upper bound on the
horizontal tangent of a hypothetical mixed separatrix.
Otherwise a constant comparison graph would repel one of
the two outermost cycles. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Bautin.Sky
open FourCycles (Params)
open Ascend (LargerSide fit)
variable {p r : Params} {m y : ℝ}

def railA (p : Params) (m : ℝ) := p.C+m-p.k*m^2
def railB (p : Params) (m : ℝ) := p.e+(1-p.A)*m+((2*p.q-1)*m+1)*off p
theorem res_expand (p : Params) (m y : ℝ) :
    res p m y=railA p m*y^2+railB p m*y+res p m 0 := by unfold res railA railB;ring

theorem dual_rail (hp : LargerSide p) (m : ℝ) :
    res p.flipped m 0=res p m 0/p.A^2 ∧ railB p.flipped m= -railB p m/p.A := by
  have := hp.pos
  have := hp.left
  constructor
  · simp only [res,dip,off,g,Params.flipped]
    field_simp;ring
  simp only [railB,off,Params.flipped]
  field_simp;ring

theorem first_sign (u : Flight p) (m : ℝ) : res p m 0=(g p+2*p.q*dip p)*(u.firstValue-m) := by
  have hh := u.value_eq
  unfold res at hh ⊢
  linear_combination hh

theorem first_weight (u : Flight p) : 0<g p+2*p.q*dip p := by
  have := u.good.force
  have := u.good.positive
  unfold dip
  positivity

theorem flat_fence (hp : LargerSide p) (u : Flight r) (hq : p.q=r.q) (hc : p.C=r.C)
    (hz : 0<res p (slope u.b) 0) (hb : 0≤railB p (slope u.b)) : Nonempty (Fence p) := by
  let a := slope u.b
  refine ⟨⟨hp,r,hq,hc,u,fun _ => a,fun _ => 0,?_,?_,?_,tendsto_const_nhds,tendsto_const_nhds,?_⟩⟩
  · intro y _;simpa using hasDerivAt_const y a
  · exact ⟨|a|+1,by positivity,fun _ _ => le_add_of_nonneg_right zero_le_one⟩
  · exact ⟨1,zero_lt_one,fun _ _ => by simp⟩
  intro y hy
  have hv := (u.north.shape (sub_pos.mpr u.good.upper) u.good.endneg).2.1
  have he : railA p a=0 := by
    unfold railA a
    rw [show p.k=r.k by simp [Params.k,hq],hc]
    linarith only [hv]
  rw [zero_mul,res_expand,he,zero_mul,zero_add]
  exact add_pos_of_nonneg_of_pos (mul_nonneg hb hy.le) hz

theorem dual_bound (hp : LargerSide p) (u : Flight r) (hq : p.q=r.q) (hc : p.C=r.C)
    (h₁ : ¬Nonempty (Fence p)) (h₂ : ¬Nonempty (Fence p.flipped)) : res p (slope u.b) 0≤0 := by
  by_contra! hn
  rcases le_total 0 (railB p (slope u.b)) with he|he
  · exact h₁ (flat_fence hp u hq hc hn he)
  apply h₂ (flat_fence hp.mirror u hq hc ?_ ?_)
  · rw [(dual_rail hp _).1]
    exact div_pos hn (sq_pos_of_pos hp.pos)
  rw [(dual_rail hp _).2]
  exact div_nonneg (neg_nonneg.mpr he) hp.pos.le

theorem res_low (hp : LargerSide p) {B : FourCycles.Positive.Profile} (hb : Ascend.FullBox p B) :
    0<res p (p.q*p.t/p.k) 0 := by
  have he := congrArg (fun v : Ascend.Base => v.2.2) (Ascend.lift_eq hp.hp hb.toRepresents)
  change _-p.θ*B.ρ*B.S=p.j at he
  have hq := hp.left
  have hk := sub_pos.mpr hp.right
  have hr : res p (p.q*p.t/p.k) 0= -p.θ*B.ρ*B.S := by
    unfold res
    rw [←he]
    simp only [off,dip,g,Params.t,Params.k]
    field_simp;ring
  rw [hr]
  exact mul_pos (mul_pos (neg_pos.mpr hp.theta) B.ρ_pos) B.S_pos

theorem dual_first {E : ℝ} (h : Ascend.WideLast p E) (hp : LargerSide p) (hd : h.Dual)
    (u : Flight h.chart) : h.chart.q*h.chart.t/h.chart.k<u.firstValue ∧ u.firstValue≤slope u.b := by
  have hh := res_low h.range h.box
  change 0<res h.chart (h.chart.q*h.chart.t/h.chart.k) 0 at hh
  rw [first_sign u] at hh
  refine ⟨sub_pos.mp (pos_of_mul_pos_right hh (first_weight u).le),?_⟩
  have hc : Continuous (fun v : Ascend.Base => res (fit p v) (slope u.b) 0) := by
    simp only [res,dip,off,g,fit,Params.k]
    fun_prop
  have hr : res h.chart (slope u.b) 0≤0 := by
    apply le_of_tendsto (hc.continuousAt.tendsto.comp h.fields)
    apply Eventually.of_forall
    intro n
    have hw := h.mirror n hp
    exact dual_bound hw u rfl rfl ((h.nests n).no_front_fence hw (h.beta n))
      ((h.nests n).no_back_fence hw (h.beta n) (hd n))
  rw [first_sign u] at hr
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hr (first_weight u))

end Chambers.Bautin.Sky
