import SkiesJetClosed261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median
open Chambers.Affine Wheel Trine
namespace Jet
variable {f g:Coeff} {w z:Data}
def Summit (f:Coeff):=∃w,Sheet w ∧ High w ∧ Route f w
theorem Route.high (h:Route f w) (hv:Sheet w) (hl:0≤L w):Summit f:=by
  let y:=Patch.point w
  have hs:Patch.model (w.k-1) y w.C=w:=Patch.model_point hv
  let g:=fun t:ℝ=>(t,y.2)
  have ht:Tendsto g (𝓝[>] y.1) (𝓝 y):=((continuous_id.prodMk continuous_const).tendsto y.1).mono_left nhdsWithin_le_nhds
  have hi:∀ᶠ t in 𝓝[>] y.1,y.1<t:=self_mem_nhdsWithin
  have ha:Sheet (Patch.model (w.k-1) y w.C):=by rwa [hs]
  obtain ⟨t,ht',hr,hu⟩:=(hi.and (ht.eventually ((Patch.sheet_near ha).and (Patch.kept (f:=f) ha (by rwa [hs]))))).exists
  refine ⟨_,hr,?_,hu⟩
  have hj:Common (Patch.model (w.k-1) y w.C) (Patch.model (w.k-1) (g t) w.C):=⟨rfl,rfl,rfl,rfl⟩
  have he:a (Patch.model (w.k-1) y w.C)<a (Patch.model (w.k-1) (g t) w.C):=by
    simp only [Patch.model,cut_a];exact mul_lt_mul_of_pos_left (sub_lt_sub_right ht' 1) hv.h.hC
  rw [hs] at he hj
  exact hl.trans_lt (hj.rises hv.h hr.h (h.signal.active hv).1 he)
theorem Route.rises (h:Route f w) (hv:Sheet w):Summit f:=by
  rcases le_or_gt 0 (L w) with he|he
  · exact h.high hv he
  have ha:ell w<0:=by rw [coeff hv.h];exact mul_neg_of_pos_of_neg (mul_pos hv.h.hC (span_pos hv.h)) he
  have hb:=Patch.state hv (h.signal.strict hv) (h.signal.active hv).1 ha
  have hp:=Patch.model_point hv
  have hc:=hv.h.hC
  have hi:Route f (Patch.model (w.k-1) (Patch.point w) w.C):=by rwa [hp]
  obtain ⟨y,hy,hg⟩:=Patch.exit (e:=true) hc ⟨hb,hi.signal⟩
  have ht:=hg.top hc hy
  have hd:=hg.toBase.of_mark hc hg.opens
  have hf:=last_signal hd (by rw [coeff hd.h,ht,mul_zero])
  exact (Patch.continue_route hc hy hd hi hf).high hd ht.ge
theorem Summit.join (h:Summit f) (v:Summit g):JoinedIn U f g:=by
  obtain ⟨w,hw,ha,s,hs,hb,hc⟩:=h
  obtain ⟨z,hz,he,t,ht,hj,hk⟩:=v
  have hm:Lane (-1) w z:=Deck.joined (e:=true) hw hz ha he
  have hi:=attach hw hm.source_mem hs hb
  have hh:=attach hz hm.target_mem ht hj
  have hl:=Lane.joins ((hi.trans hm).trans hh.symm) hc.target_mem hk.target_mem
  exact (hc.trans hl).trans hk.symm
end Jet
theorem positive_sink : Bridges (Branch 1 (-1)):=by
  intro w z hw hz
  obtain ⟨ha,hb⟩:=Jet.route_weak hw
  obtain ⟨he,hf⟩:=Jet.route_weak hz
  exact (hb.rises ha).join (hf.rises he)
end Chambers.Skies.Median