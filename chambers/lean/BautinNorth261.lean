import BautinUpper261

/-! The oblique saddle, if present above the equator of the affine
chart, is unique and is radially outgoing. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Bautin.Sky
open FourCycles (Params)
variable {p : Params} {v w : Space}

def slope (a : Space) := a.1.1/a.1.2

structure North (p : Params) (v : Space) : Prop where
  pole : v.2=0
  upper : 0<v.1.2
  rest : saddle (model p) v

theorem North.shape (h : North p v) (hk : 0<p.k) (hC : p.C<0) :
    0<slope v ∧ p.k*(slope v)^2-slope v=p.C ∧
    2*p.k*slope v<1 ∧ 0<radial (model p) v := by
  obtain ⟨⟨x,y⟩,z⟩ := v
  obtain ⟨hz,hy,he⟩ := h
  change z=0 at hz
  change 0<y at hy
  subst z
  obtain ⟨hu,_,ha,ht⟩ := Equator.data he
  change x^2+y^2=1 at hu
  have h₁ : p.k*x^2-x*y=p.C*y^2 := by
    apply mul_left_cancel₀ hy.ne'
    simp [ang,hom,model] at ha
    unfold Params.k; linarith only [ha]
  have hx : 0<x := by
    by_contra! hn
    linarith only [h₁,mul_nonpos_of_nonpos_of_nonneg hn hy.le,
      mul_nonneg hk.le (sq_nonneg x),mul_neg_of_neg_of_pos hC (sq_pos_of_pos hy)]
  have hr : radial (model p) ((x,y),0)=x := by
    simp [radial,hom,model]
    unfold Params.k at h₁
    linear_combination x*hu-x*h₁
  have hd : turn (model p) (x,y)=y-2*p.k*x := by
    simp [turn,model]
    unfold Params.k at h₁ ⊢
    linear_combination (y-2*(1-p.q)*x)*hu+3*x*h₁
  rw [hr,hd] at ht
  refine ⟨div_pos hx hy,?_,?_,hr.symm ▸ hx⟩
  · change p.k*(x/y)^2-x/y=p.C
    field_simp; linarith only [h₁]
  change 2*p.k*(x/y)<1
  rw [←mul_div_assoc,div_lt_one hy]
  linarith only [(mul_pos_iff_of_pos_right hx).mp ht]

theorem North.unique (h : North p v) (h' : North p w) (hk : 0<p.k) (hC : p.C<0) : w=v := by
  obtain ⟨_,ha,hb,_⟩ := h.shape hk hC
  obtain ⟨_,hc,hd,_⟩ := h'.shape hk hC
  have hs : slope v=slope w := by
    apply sub_eq_zero.mp
    refine (mul_eq_zero.mp (show (slope v-slope w)*(p.k*(slope v+slope w)-1)=0 from ?_)).resolve_right ?_
    · linarith only [ha,hc]
    linarith only [hb,hd]
  have hv : Affine.sq v.1=1 := by simpa [Affine.sq,h.pole] using h.rest.1.1
  have hw : Affine.sq w.1=1 := by simpa [Affine.sq,h'.pole] using h'.rest.1.1
  unfold slope at hs
  rw [div_eq_div_iff h.upper.ne' h'.upper.ne'] at hs
  rcases Equator.antipodal hv hw (show Affine.wedge v.1 w.1=0 by unfold Affine.wedge;linarith) with he|he
  · exact Prod.ext he (h'.pole.trans h.pole.symm)
  have hh := h'.upper
  rw [he] at hh
  exact (h.upper.not_gt (neg_pos.mp hh)).elim

end Chambers.Bautin.Sky
