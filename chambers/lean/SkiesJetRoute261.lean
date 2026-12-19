import SkiesJetBirth261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Jet
open Chambers.Affine Wheel Trine
variable {w z:Data} {s t:ℝ} {f g:Coeff}
theorem lit (h:Wake w) (ht:tr w.f w.q<0):Lit w (-1):=.inr ⟨by simpa using ht,h⟩
theorem reg (h:w.Roots) (ha:Lifted (-1) w) (hf:Turns w) (ht:tr w.f w.q<0):w.f∈U:=
  ha.fair.self_of_nhds (affine_good h hf ht.ne)
theorem active_reg (h:w.Roots) (hu:0<test w) (hv:Wake w) (ht:tr w.f w.q<0):w.f∈U:=
  reg h (lit_lift h hu (lit hv ht) (.inl rfl)) ((lit hv ht).turns h) ht
theorem attach (h:Sheet w) (hg:Lifted (-1) w) (ht:t<0) (hv:Wake (atRate w t)):
    Lane (-1) (atRate w t) w:=by
  have hh:atRate (atRate w t) 0=w:=by rw [reset,rzero h.h h.ht]
  have he:=sink_end (at_roots h.h t) h.hs hv (at_neg h.h ht) (hh.symm ▸ hg)
  rwa [hh] at he
theorem share (h:Sheet w) (hs:s<0) (ht:t<0) (ha:Wake (atRate w s)) (hb:Wake (atRate w t)):
    JoinedIn U (atRate w s).f (atRate w t).f:=by
  have hi {s t:ℝ} (hv:s≤t) (ht:t<0) (ha:Wake (atRate w s)):
      JoinedIn U (atRate w s).f (atRate w t).f:=by
    have hl (r:ℝ) (hr:r∈Icc s t): (atRate w r).f∈U:=by
      have hh:Wake (atRate w r):=by
        have hg:=ha.recedes (at_roots h.h s) (show r∈Ico (rate (atRate w s)) 0 by rw [rt];exact ⟨hr.1,hr.2.trans_lt ht⟩)
        rwa [reset] at hg
      exact active_reg (at_roots h.h r) h.hs hh (at_neg h.h (hr.2.trans_lt ht))
    have he:=((convex_Icc s t:Convex ℝ _).isPathConnected ⟨s,le_rfl,hv⟩).joinedIn s ⟨le_rfl,hv⟩ t ⟨hv,le_rfl⟩
    exact (he.map (continuous_rate h.h).continuousOn).mono (by rintro _ ⟨r,hr,rfl⟩;exact hl r hr)
  exact (le_total s t).elim (fun hz=>hi hz ht ha) (fun hz=>(hi hz hs hb).symm)
def Route (f:Coeff) (w:Data):=∃t<0,Wake (atRate w t) ∧ JoinedIn U f (atRate w t).f
theorem Route.get (h:Route f w) (hv:Sheet w) (ht:t<0) (hg:Wake (atRate w t)):JoinedIn U f (atRate w t).f:=by
  obtain ⟨s,hs,ha,hb⟩:=h;exact hb.trans (share hv hs ht ha hg)
theorem Route.join (h:Route f w) (hv:Sheet w) (hg:Route g w):JoinedIn U f g:=by
  obtain ⟨s,hs,ha,hb⟩:=hg
  exact (h.get hv hs ha).trans hb.symm
theorem Route.prepend (h:Route f w) (hg:JoinedIn U g f):Route g w:=by
  obtain ⟨s,hs,ha,hb⟩:=h;exact ⟨s,hs,ha,hg.trans hb⟩
theorem Signal.route (h:Signal w) (hv:Sheet w):∃f,Route f w:=by
  obtain ⟨t,ht,ha⟩:=h
  exact ⟨_,t,ht,ha,JoinedIn.refl (active_reg (at_roots hv.h t) hv.hs ha (at_neg hv.h ht))⟩
theorem route_weak (h:Branch 1 (-1) w):Sheet (atRate w 0) ∧ Route w.f (atRate w 0):=by
  have ht:tr w.f w.q<0:=by simpa using h.2.2
  have hg:0<test w:=by simpa using h.2.1
  have hr:=h.1.h
  refine ⟨at_sheet hr hg,rate w,hr.tq.symm.trans_lt (mul_neg_of_pos_of_neg hr.hC ht),?_⟩
  rw [reset,rt_self];exact ⟨h.1.wake zero_lt_one,JoinedIn.refl h.1.reg⟩
theorem Route.signal (h:Route f w):Signal w:=⟨h.choose,h.choose_spec.1,h.choose_spec.2.1⟩
theorem transfer (h:Wake w) (hv:z.Roots) (ht:Turns z) (hg:JoinedIn U w.f z.f):Wake z:=by
  obtain ⟨G,hG⟩:=h
  have ha:G∈(field w.f).cycles:=Return.orbit_isolated (nonneutral hg.source_mem) hG.orbit
  have hd:(field z.f).cycles.encard≠0:=by
    rw [←count_eq hg];exact encard_ne_zero.mpr ⟨G,ha⟩
  obtain ⟨K,hK⟩:=encard_ne_zero.mp hd
  exact ⟨K,hK.1,wraps hv ht K hK.1,hv.zn.2.1⟩
end Chambers.Skies.Median.Jet