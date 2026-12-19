import InletSpan261
import SctCarryTrap261

/-! A strict inward guard at the weak parameter is equivalent
    to a supported split double. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet
open Node.Elliptic (Trap)
variable {a:Sheet}
namespace Valid
variable (h:a.Valid)
include h

theorem weak:Rotor (a.F 0):=h.rotor (by linarith only [h.pos])
theorem hp (t:ℝ):0<det (a.F t) 0:=h.pos.trans_eq (a.mark _).2.2.symm
theorem hl (t:ℝ):LeadingRegular (a.F t):=leading_of_good_infinity (h.range t).sector.infty.1
theorem finite (t:ℝ):(zeros (a.F t)).Finite:=Zeros.finite (h.hl _) (h.simple _)
theorem trap_of_seen (ht:t∈h.route.seen):Trap (a.F 0):=by
  obtain ⟨x,K,hK⟩:=ht
  have hh:Tall (a.F 0) K:=by intro p hp; simpa [F] using a.high hK.periodic hK.pole p hp
  have hn:0-t<0:=sub_neg.mpr hK.ht.1
  obtain ⟨g,H,hH,_,he,hp⟩:=(strict h.weak hK.guard hK.periodic hK.pole (h.hp t) hK.rim hh (a.shift _ _) hn.ne).2 hn
  exact ⟨g,H,hH,he,hp⟩
theorem seen_of_trap (hp:Trap (a.F 0)):h.route.seen.Nonempty:=by
  have hh:=hp.birth h.weak (h.hl 0) (h.simple 0) (h.hp 0)
  have hc:Tendsto a.F (𝓝[>] (0:ℝ)) (𝓝 (a.F 0)):=(a.continuous.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨t,ht,hg⟩:=((show ∀ᶠ t in 𝓝[>] (0:ℝ),t∈Ioo 0 a.cap from Ioo_mem_nhdsGT h.size).and (hc.eventually hh)).exists
  have he:=a.mark t
  obtain ⟨G,hG,hs⟩:=(hg ⟨he.1,ht.1.trans_eq he.2.1.symm⟩).self_of_nhds he.1
  obtain ⟨x,hx⟩:=h.route.crossing ht hG hs
  exact ⟨t,x,G,hx⟩
theorem from_trap (hw:a.w<1) (hp:Trap (a.F 0)):a.Supported:=by
  obtain ⟨t,ht⟩:=h.seen_of_trap hp
  exact h.from_seen hw ht
theorem backwards (hs:0<a.sign) (hx:0<x):
    ∀ᶠ t in 𝓝[<] (0:ℝ),Rotor (a.F t) ∧ ∃y∈Ioo 0 x,∃G,(field (a.F t)).PeriodicOrbit G ∧
      FourCycles.Surrounds G 0 ∧ peg y∈rim G:=by
  have hh:=h.repels hs
  obtain ⟨R,hR,hb⟩:=Hopf.cubic (a.mark 0).1 (a.mark 0).2.1 (h.hp 0) hh.ne'
  have hc:Tendsto a.F (𝓝[<] (0:ℝ)) (𝓝 (a.F 0)):=(a.continuous.tendsto 0).mono_left nhdsWithin_le_nhds
  have ht:=hc.prodMk_nhds (tendsto_const_nhds (x:=(0:Plane)))
  filter_upwards [self_mem_nhdsWithin,hc.eventually h.weak.near,ht.eventually (hb x hx)] with t ht hr hb
  have hz:=(a.mark t).1
  have hs:tr (a.F t) 0*Hopf.first (a.F 0) 0<0:=by rw [(a.mark t).2.1];exact mul_neg_of_neg_of_pos ht hh
  obtain ⟨G,hG,hsub,_⟩:=(hb hz).2 hs
  have k:=periodic_guard (hr hz) (h.hp t) hG.1.1.1 hG.1.2.2
  obtain ⟨y,hy,hi⟩:=k.peg
  have he:=Metric.mem_ball.mp (hsub hi.1)
  have hu:y<x:=by simpa [peg,Prod.dist_eq,Real.dist_eq,abs_of_pos hy,hx] using he
  exact ⟨hr hz,y,⟨hy,hu⟩,G,hG.1.1.1,hG.1.2.2,hi⟩
theorem twins (hs:0<a.sign) (hp:Trap (a.F 0)):∀ᶠ t in 𝓝[<] (0:ℝ),¬noPair (a.F t):=by
  obtain ⟨g,H,hg,he,hh⟩:=hp
  obtain ⟨x,hx,hr⟩:=hg.peg
  obtain ⟨s,hs',hR,y,hy,G,hG,hG',hG''⟩:=(eventually_mem_nhdsWithin.and (h.backwards hs hx)).exists
  have k:=periodic_guard hR (h.hp s) hG hG'
  have hc:Tendsto a.F (𝓝[<] (0:ℝ)) (𝓝 (a.F 0)):=(a.continuous.tendsto 0).mono_left nhdsWithin_le_nhds
  filter_upwards [h.backwards hs hy.1,(eventually_gt_nhds (show s<0 from hs')).filter_mono nhdsWithin_le_nhds,
    hc.eventually (he.near hg),hc.eventually (hh.near hg h.weak)] with t ht hs' he hh hn
  obtain ⟨rt,z,hz,L,hL,hL',hL''⟩:=ht
  have hT:Tall (a.F t) G:=by intro p hp;simpa [F] using a.high hG hG' p hp
  obtain ⟨f,K,hK,hpeg,hE,_⟩:=(strict rt k hG hG' (h.hp s) hG'' hT (a.shift _ _) (sub_pos.mpr hs').ne').1 (sub_pos.mpr hs')
  have hsp:0<spin (a.F t) (peg y):=by simpa [F,spin,vel,hom,peg,wedge] using mul_pos hy.1 hy.1
  obtain ⟨J,hJ,_,hsub,hJ'⟩:=hg.forward_shell rt hK he (hh rt.base) hE.exits (h.finite _)
    (peg_lt hr hy.1 hy.2) (fun hi=>inner_ne hi hpeg.1) hsp
  exact hsub ((hn ⟨hL,hL'⟩ ⟨hJ,hJ'⟩) ▸ hL''.1) (peg_lt hpeg hz.1 hz.2)
end Valid
theorem Carries.trap (h:a.Carries f):Trap (a.F 0):=by
  obtain ⟨v,t,⟨u,x,K,_,_,_,hu,_⟩,_⟩:=h
  exact v.trap_of_seen ⟨x,K,hu⟩
end Sheet

end Chambers.Sct.Inlet
