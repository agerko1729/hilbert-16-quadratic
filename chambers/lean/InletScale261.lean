import InletSea261

/-! Homogeneity of the polynomial test under changes of the
    marked reciprocal height. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet
variable {a b:Sheet} {i c r:ℝ}
def Blend (a b:Sheet) (r:ℝ):=0<r ∧ b.q=a.q ∧ b.u=r*a.u ∧ b.v=r*a.v
namespace Blend
variable (h:a.Blend b r)
include h
theorem wk (x:ℝ):b.wk (r*x)=r^2*a.wk x:=by unfold Sheet.wk;rw [h.2.1,h.2.2.1,h.2.2.2];ring
theorem nk (i:ℝ):b.nk (r*i)=r*a.nk i:=by unfold Sheet.nk;rw [h.2.1,h.2.2.2];ring
theorem dk (i:ℝ):b.dk (r*i)=r*a.dk i:=by unfold Sheet.dk;rw [h.2.2.1];ring
theorem bk (i:ℝ):b.bk (r*i)=r*a.bk i:=by unfold Sheet.bk;rw [h.nk];ring
theorem ck (i:ℝ):b.ck (r*i)=r^3*a.ck i:=by unfold Sheet.ck;rw [h.2.2.2];ring
theorem φ (i x:ℝ):b.φ (r*i) (r*x)=r^2*a.φ i x:=by unfold Sheet.φ;rw [h.nk,h.2.2.2];ring
theorem pk (i x:ℝ):b.pk (r*i) (r*x)=r^2*a.pk i x:=by unfold Sheet.pk;rw [h.bk,h.nk,h.2.1,h.2.2.2];ring
theorem mk (i x:ℝ):b.mk (r*i) (r*x)=r^3*a.mk i x:=by unfold Sheet.mk;rw [h.φ,h.pk,h.nk,h.2.1,h.2.2.1];ring
theorem sea (hs:a.Sea c i):b.Sea (c/r) (r*i):=by
  have hr:=h.1
  have he:c/r*b.ck (r*i)=r^2*(c*a.ck i):=by rw [h.ck];field_simp
  obtain ⟨hc,hu,hv,hn,hm,hp⟩:=hs
  unfold Sea
  rw [h.2.2.1,h.2.2.2,h.nk,h.mk,h.dk,h.wk,h.bk,he]
  refine ⟨div_pos hc hr,mul_lt_mul_of_pos_left hu hr,mul_lt_mul_of_pos_left hv hr,mul_pos hr hn,
    mul_pos (pow_pos hr _) hm,?_⟩
  intro x hx
  let X:=x/r
  have hz:x=r*X:=(mul_div_cancel₀ _ hr.ne').symm
  rw [hz] at hx ⊢
  have hh:X∈Icc a.u a.v:=⟨(mul_le_mul_iff_right₀ hr).mp hx.1,(mul_le_mul_iff_right₀ hr).mp hx.2⟩
  obtain ⟨hf,hq,hg,hh,hw⟩:=hp _ hh
  rw [h.φ,h.pk,h.mk]
  refine ⟨mul_pos (sq_pos_of_pos hr) hf,mul_pos (sq_pos_of_pos hr) hq,?_,?_,?_⟩
  · rcases hg with hg|hg
    · left;linarith only [mul_lt_mul_of_pos_left hg (pow_pos hr 4)]
    right;linarith only [mul_lt_mul_of_pos_left hg hr]
  · linarith only [mul_lt_mul_of_pos_left hh (pow_pos hr 3)]
  linarith only [mul_lt_mul_of_pos_left hw (pow_pos hr 6)]
end Blend
end Sheet
end Chambers.Sct.Inlet
