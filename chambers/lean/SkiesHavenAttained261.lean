import SkiesHavenCoincide261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven
open Chambers.Affine Trine
open Offset (Raw)
open FourCycles (Params)
open Ascend.Basin (side well well_val)
open Fence.Two (quartic value)
variable {p:Params}
theorem usable (r:Coast.Row p) (hc:p.C<0) (ha:0<p.A) (hb:0<p.β):side p false:=by
  obtain ⟨u,hu,he⟩:=r.β ha hc
  have h₁: -1<r.b:=by
    rw [he] at hb
    linarith only [pos_of_mul_pos_right hb hu.le]
  obtain ⟨x,hx,hv⟩:=exists_between r.bc
  have ho:=hv.trans r.right
  refine ⟨-x,⟨(neg_pos.mpr ho).le,by linarith only [hx,h₁]⟩,?_⟩
  rw [well_val p (neg_pos.mpr ho),neg_neg,neg_sq,←value ho.ne,r.quad]
  exact mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg
    (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hc (sub_pos.mpr (r.ab.trans hx))) (sub_pos.mpr hx)) (sub_neg.mpr hv))
      (sub_neg.mpr (ho.trans r.top))
theorem apex (p:Params) (ha:0<p.A):root p p.A=Ascend.vertex p:=by
  unfold root Ascend.vertex
  rw [p.xNull_eq]
  congr 1;field_simp
end Chambers.Skies.Median.Haven
namespace Chambers.Skies.Median.Pole.Shore
open Chambers.Affine Trine
open FourCycles (Params)
variable {w:Data} {p:Pole w} (h:p.Shore)
include h
open Haven
theorem supports (ht:Weak w) (hb:0<h.par.β):Quay h.par:=
  ⟨h.head,h.incl,h.smaller,h.Cneg,(h.position ht).1,hb,Haven.usable h.row h.Cneg h.head hb⟩
theorem initial_edge (ho:p.σ=1) (ht:Weak w):w.q=h.deck.edge h.par h.par.A:=by
  unfold Deck.edge Deck.rise
  rw [apex h.par h.head,←(h.position ht).2]
  have he:h.deck.inflate (h.val w.q)=p.map w.q:=by
    unfold Deck.inflate Deck.T
    rw [h.initial_B ho]
    change (p.raw.B*h.ray.s*(h.ray.change.map p.center).1,h.ray.s*(h.ray.change.map p.center).2)=p.center
    have hv:h.ray.change.map p.center=(p.center.1/(p.raw.B*h.ray.s),p.center.2/h.ray.s):=
      scaled_image (r:=p.raw) h.ray p.center
    rw [hv];dsimp only
    rw [mul_div_cancel₀ _ (mul_ne_zero (show p.raw.B≠0 from h.ray.B_ne) h.ray.hs.ne'),mul_div_cancel₀ _ h.ray.hs.ne']
  rw [he,←h.initial_map ho,h.deck.back_map h.par (h.initial_pos ho).ne']
theorem attained (ho:p.σ=1) (ht:Weak w) (hb:0<h.par.β) (hm:w.m<0):h.deck.Installed h.par w:=
  ⟨h.initial_fit ho,h.supports ht hb,h.initial_pos ho,neg_of_mul_neg_left ((h.initial_shear ho).trans_lt hm)
    (h.initial_pos ho).le,h.h,(h.initial_field ho).symm,h.initial_edge ho ht⟩
end Chambers.Skies.Median.Pole.Shore