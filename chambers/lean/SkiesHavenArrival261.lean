import SkiesHavenScale261
import AscendValeRates261
import SkiesHavenBounds261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Pole.Shore
open Chambers.Affine Trine
open FourCycles (Params)
variable {w:Data} {p:Pole w} (h:p.Shore)
include h
open Haven
theorem reverse_first (ho:p.σ=1) (ht:Weak w):
    (p.l*h.ratio₀)*Hopf.first (Bautin.model h.par) (Ascend.vertex h.par)= -Hopf.first w.f w.q:=by
  have hb:p.raw.B<0:=by simpa only [ho,one_mul] using p.signB h.h
  have hh:tr p.raw.make p.center=0:=((p.frame h.h).eigenvalues w.q).1.trans ht
  have hd:0<det p.raw.make p.center:=h.h.marked.2.1.2.trans_eq ((p.frame h.h).eigenvalues w.q).2.symm
  have he:Hopf.first (Bautin.model h.par) (h.val w.q)= -Hopf.first p.raw.make p.center:=
    scaled_first h.ray p.center hb h.Ypos hh hd
  rw [←(h.position ht).2,he,mul_neg,h.tilt_first ho ht]
theorem order_sign (ho:p.σ=1) (ht:Weak w):
    ∃u>0,Hopf.first (Bautin.model h.par) (Ascend.vertex h.par)= -u*ell w:=by
  have he:=h.reverse_first ho ht
  have hl:0<p.l:=by simpa only [ho,one_mul] using p.large h.h
  obtain ⟨s,hs,hv⟩:=first_mul h.h ht
  rw [hv] at he
  have hj:=mul_pos hl h.ratio_pos
  refine ⟨_,div_pos hs hj,?_⟩
  rw [neg_mul,div_mul_eq_mul_div,←neg_div]
  exact (eq_div_iff hj.ne').mpr (by rwa [mul_comm])
theorem arrival (ho:p.σ=1) (ht:Weak w) (hu:Ascend.Basin.Area h.par) (he:ell w<0):
    Ascend.Basin.Mark h.par ∧ 0<Ascend.Shelf.grade h.par:=by
  have hm:Ascend.Basin.Mark h.par:=⟨hu,(h.position ht).1⟩
  refine ⟨hm,(Ascend.Basin.Vale.grade_pos hm).mpr ?_⟩
  obtain ⟨s,hs,hv⟩:=h.order_sign ho ht
  rw [hv];exact mul_pos_of_neg_of_neg (neg_neg_of_pos hs) he
end Chambers.Skies.Median.Pole.Shore