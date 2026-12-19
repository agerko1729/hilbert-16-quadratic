import SkiesJetFalls261

/-! A single periodic orbit with middle source and positive
line test belongs to one connected component. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median
open Chambers.Affine Wheel Trine
variable {w z:Data}
theorem Branch.toSource (h:Branch 1 1 w):Source w:=
  ⟨h.1.h,by simpa using h.2.2,by simpa using h.2.1,h.1.reg,h.1.size⟩
theorem Source.attracts (h:Source w):ell w<0:=by
  apply h.not_positive.lt_of_ne
  intro he
  have ha:L w=0:=by rw [coeff h.h] at he;exact (mul_eq_zero.mp he).resolve_left (mul_pos h.h.hC (span_pos h.h)).ne'
  let f:=fun t:ℝ=>{w with A:=t}
  have hu:Data.Smooth f w.A:=by constructor <;> unfold f <;>fun_prop
  have hs:Hub 1 w:=⟨h.h,h.reg,h.one⟩
  have ht:∀ᶠ t in 𝓝[>] w.A,w.A<t:=self_mem_nhdsWithin
  obtain ⟨t,ht,hk⟩:=(ht.and ((hs.kept zero_lt_one hu rfl).filter_mono nhdsWithin_le_nhds)).exists
  have hr:(f t).Roots:=⟨h.h.k,h.h.hA.trans ht,h.h.hB,h.h.hC,h.h.v⟩
  obtain ⟨hp,_,hv⟩:=hk hr
  have hm:Source (f t):=⟨hr,pos_of_mul_pos_right hv h.ht.le,h.hu,hp.reg,hp.size⟩
  have hc:Common w (f t):=⟨rfl,rfl,rfl,rfl⟩
  have he:=hc.rises h.h hr (higher h.h h.hu ha.ge).2 (sub_lt_sub_right ht w.C)
  rw [ha] at he
  have hv:=hm.not_positive
  rw [coeff hr] at hv
  exact hv.not_gt (mul_pos (mul_pos hr.hC (span_pos hr)) he)
theorem Source.ends (h:Source w):Jet.Linked w:=
  (Jet.dry_falls (h.dry h.attracts.ne)).prepend (h.lane h.attracts.ne)
theorem Source.connects (h:Source w) (g:Source z):JoinedIn U w.f z.f:=by
  obtain ⟨v,hv,he,hj⟩:=h.ends
  obtain ⟨u,hu,hf,hk⟩:=g.ends
  have hl:Lane 1 v u:=Deck.joined (e:=false) hv hu he hf
  exact Lane.joins ((hj.trans hl).trans hk.symm) h.reg g.reg
theorem positive_source : Bridges (Branch 1 1):=
  fun _ _ h g=>h.toSource.connects g.toSource
end Chambers.Skies.Median