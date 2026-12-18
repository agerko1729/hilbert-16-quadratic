import AscendFlatStrength261
import BautinMeasure261

/-! Inverse of the larger saddle chart at a negative
order-three mark. Recover the oscillator coefficient
from the elliptic frequency. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Focused
open FourCycles (Params)
open Bautin (model opposite)
variable {p : Params} (h : Focused p) (hz : Hopf.first (model p) (vertex p)=0)
    (h₅ : strength p=5)
include h hz h₅

theorem restore : ∃ c, Bautin.Wide p.q c ∧ opposite p.q c=p := by
  have hp : 0<p.q := h.q
  have hk : p.q<1 := sub_pos.mp h.k
  have hw := h.pos
  have ht : 0<1+2*p.q := by positivity
  have hl : 0<4-2*p.q := by linarith
  have hu : u p=(1+2*p.q)/5 := by
    unfold u
    apply (div_eq_div_iff (add_pos zero_lt_one h.range.1).ne' (by norm_num)).mpr
    unfold strength at h₅
    linarith only [h₅]
  have hi : 1/3<p.q := by
    have hh := h.low hz
    rw [hu] at hh
    linarith only [hh]
  let c := -p.t/omega p
  have hh : c<0 := div_neg_of_neg_of_pos (neg_neg_of_pos (inv_pos.mpr ht)) hw
  let r := opposite p.q c
  have hA : p.A=(4-2*p.q)/(1+2*p.q) := by
    apply (eq_div_iff ht.ne').mpr
    unfold strength at h₅
    linarith only [h₅]
  have hC : p.C=r.C := by
    have hx := h.coeff hz
    rw [hu,ratio₀,hA] at hx
    dsimp [r,opposite,c,Params.t,Params.k] at hx ⊢
    generalize he : 1+2*p.q=x at ht hx ⊢
    generalize hf : 4-2*p.q=y at hl hx ⊢
    field_simp at hx ⊢
    rw [←he,←hf] at hx ⊢
    linarith only [hx]
  have he : p.e=r.e := by
    have hx := h.sq
    rw [hA,hC] at hx
    dsimp [r,opposite,c,Params.t] at hx ⊢
    generalize he : 1+2*p.q=x at ht hx ⊢
    generalize hf : 4-2*p.q=y at hl hx ⊢
    field_simp at hx ⊢
    rw [←he,←hf] at hx ⊢
    linarith only [hx]
  have hj : p.j=r.j := by
    rw [←h.ceiling_eq]
    unfold ceiling
    rw [hA,hC,he]
    dsimp [r,opposite,Params.t]
    have hc := hh.ne
    generalize he : 1+2*p.q=x at ht ⊢
    generalize hf : 4-2*p.q=y at hl ⊢
    field_simp
    ring
  have hr : r=p := by
    have hs (a b : Params) (h₁ : a.q=b.q) (h₂ : a.C=b.C) (h₃ : a.A=b.A)
        (h₄ : a.e=b.e) (h₅ : a.j=b.j) : a=b := by cases a;cases b;congr
    exact hs _ _ rfl hC.symm hA.symm he.symm hj.symm
  have hn : r.θ<0 := by rw [hr];exact h.scale
  have hf : (1-p.q)*(1+2*p.q)^2-5*c^2*(p.q+3)≠0 := by
    intro hv
    apply hn.ne
    have h₀ := sub_pos.mpr hk
    have hc := hh.ne
    dsimp [Params.θ,Params.k,r,opposite]
    generalize he : 1+2*p.q=x at ht ⊢
    generalize hf : 4-2*p.q=y at hl ⊢
    field_simp
    rw [←he,←hf]
    linear_combination (1-3*p.q)*hv
  exact ⟨c,⟨⟨hk,ht,hp.ne',by linarith,hh.ne,hf⟩,hi,hh,hn⟩,hr⟩

end Chambers.Ascend.Focused