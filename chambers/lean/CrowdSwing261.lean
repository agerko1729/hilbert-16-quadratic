import CrowdLens261

/-! Differential identity for both directions of
the potential-coordinate map. -/
open Set Function
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd
variable {w : Binest.Data} {x : ℝ→Plane} {t s e : ℝ}
def response (w : Binest.Data) (p : Plane) :=
  swing p (rhythm w (see w p)) (H w (see w p))
def returned (w : Binest.Data) (s e : ℝ) (p : Plane) :=
  s • vel (C w) p+(e*raised p,0)

namespace Roots
variable (h : Roots w)
include h
theorem lens_d (hx : HasDerivAt x (s • vel (C w) (x t)) t) (hp : x t∈J w) :
    HasDerivAt (lens w ∘ x) (s • response w (lens w (x t))) t := by
  let p := x t
  let v := p.2⁻¹
  let z := raised p
  let f := fun u=>(x u).2⁻¹
  have hy : 0<p.2 := h.high hp
  have hv : v∈Ioo 0 w.X := h.interval hp
  rw [motion _ _ hy.ne'] at hx
  have h₁ : HasDerivAt (fun u=>(x u).1) (s*(w.q*z^2+(H w v+v)*z+R w v)) t := hx.fst
  have h₂ : HasDerivAt (fun u=>(x u).2) (s*(p.2*z)) t := hx.snd
  have h₃ : HasDerivAt f (-s*v*z) t := (h₂.fun_inv hy.ne').congr_deriv (by change -(s*(p.2*z))/p.2^2= -s*p.2⁻¹*z;field_simp)
  have h₄ : HasDerivAt (raised ∘ x) (s*(w.q*z^2+H w v*z+R w v)) t := (h₁.fun_add h₃).congr_deriv (by ring)
  have h₅ : HasDerivAt (axial w ∘ f) (-s*w.q*axial w v*z) t :=
    ((h.axial_d hv.1).comp t h₃).congr_deriv (by field_simp [hv.1.ne'])
  have h₆ := ((h.theta_d hv).comp t h₃).fun_neg
  obtain ⟨ha,hb⟩ := h.axial_eq hv
  refine ((h₅.fun_mul h₄).prodMk h₆).congr_deriv ?_
  unfold response;rw [h.see_lens hp]
  apply Prod.ext
  · change -s*w.q*axial w v*z*z+axial w v*(s*(w.q*z^2+H w v*z+R w v))=
      s*(H w v*(axial w v*z)-2*rhythm w v*(-theta w v))
    linear_combination s*ha
  change -(steep w v/normH w*(-s*v*z))=s*(rhythm w v*(axial w v*z))
  linear_combination -s*z*hb

theorem state_d (hx : HasDerivAt x (s • response w (x t)+(e*(x t).1,0)) t) (hp : x t∈swingSet) :
    HasDerivAt (state w ∘ x) (returned w s e (state w (x t))) t := by
  let p := state w (x t)
  let v := see w (x t)
  let z := raised p
  have hy : p.2=v⁻¹ := rfl
  have hv : v∈Ioo 0 w.X := h.see_mem hp
  have hz : (x t).1=axial w v*z := by
    have hh := congrArg Prod.fst (h.lens_state hp)
    change axial w p.2⁻¹*z=(x t).1 at hh
    rwa [hy,inv_inv,eq_comm] at hh
  have ht' : (x t).2= -theta w v := by rw [h.see_theta hp,neg_neg]
  have h₁ : HasDerivAt (fun u=>(x u).1) (s*(H w v*(x t).1-2*rhythm w v*(x t).2)+e*(x t).1) t := hx.fst
  have h₂ : HasDerivAt (fun u=>(x u).2) (s*(rhythm w v*(x t).1)+0) t := hx.snd
  obtain ⟨ha,hb⟩ := h.axial_eq hv
  have h₃ : HasDerivAt (see w ∘ x) (-s*v*z) t := by
    have hh := (h.inverse_d (h.see_dom hp)).comp t (h₂.fun_neg.mul_const (normH w))
    refine hh.congr_deriv ?_
    change (steep w v)⁻¹*(-(s*(rhythm w v*(x t).1)+0)*normH w)=_
    rw [hz,←mul_assoc (rhythm w v),hb]
    field_simp [(h.steep_pos hv).ne',h.factor.ne'];ring
  have h₄ : HasDerivAt (axial w ∘ (see w ∘ x)) (-s*w.q*axial w v*z) t :=
    ((h.axial_d hv.1).comp t h₃).congr_deriv (by field_simp [hv.1.ne'])
  have hn := (h.axial_pos hv.1).ne'
  have h₅ := (h₁.fun_div h₄ hn).fun_sub h₃
  refine (h₅.prodMk (h₃.fun_inv hv.1.ne')).congr_deriv ?_
  change _=returned w s e p
  rw [returned,motion _ _ (h.high (h.state_mem hp)).ne',hy,inv_inv]
  apply Prod.ext
  · change ((s*(H w v*(x t).1-2*rhythm w v*(x t).2)+e*(x t).1)*axial w v-
      (x t).1*(-s*w.q*axial w v*z))/(axial w v)^2-(-s*v*z)=
      s*(w.q*z^2+(H w v+v)*z+R w v)+e*z
    rw [hz,ht',mul_neg,←ha]
    field_simp;ring
  change -(-s*v*z)/v^2=s*(v⁻¹*z)+0
  field_simp [hv.1.ne'];ring
end Roots
end Chambers.Fence.Crowd
