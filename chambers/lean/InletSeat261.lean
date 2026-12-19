import InletChannel261
import InletAxisEnd261
import InletFirst261

/-! An occupied sheet with strictly positive active lower
    saddle trace selects a unique double via the secant shift. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet
variable {a:Sheet}
namespace Seat
variable (h:a.Seat t)
include h
theorem bank:(a.twin t).Bank (a.stop t):=
  ⟨h.rail,(min_le_left ..).trans_eq h.cap.symm,fun s hs=>(h.vertical (hs.2.trans_le (min_le_right ..))).sector.pull (h.push s) h.direct⟩
def line:Route:=h.bank.channel
theorem within (ht:t∈Ioo 0 a.cap):t∈h.line.interval:=⟨ht.1,lt_min ht.2 h.ahead⟩
theorem mark (s:ℝ):vel (a.slide t s) 0=0 ∧ tr (a.slide t s) 0=s ∧ det (a.slide t s) 0=a.Δ:=by
  obtain ⟨he,hd⟩:=(h.push s).eigenvalues 0
  simp only [act_zero,add_zero,Twin.Pair.turn_trace,Twin.Pair.turn_index,h.disc] at he hd
  exact ⟨by simp [vel,hom,slide],he,hd⟩
theorem marked (hs:s∈h.line.interval) (ho:Tests.At (a.slide t s) 0):s∈h.line.seen:=by
  have hc:=ho.push (h.push s).inverse
  simp only [act_zero,neg_zero,zero_add] at hc
  have ht:(field ((a.twin t).turn s)).trace 0≠0:=by rw [field_trace,Twin.Pair.turn_trace];exact hs.1.ne'
  obtain ⟨G,hG,hg⟩:=hc.showUp.resolve_left ht
  obtain ⟨x,hx⟩:=h.line.crossing hs hG hg
  exact ⟨x,G,hx⟩
theorem rejects (hr:0≤(a.twin t).traceR (a.stop t) ((a.twin t).saddleRoot (a.stop t)))
    (ho:(field ((a.twin t).turn (a.stop t))).PeriodicOrbit K) (hs:FourCycles.Surrounds K 0):False:=by
  rcases min_choice a.cap (a.cutTime t) with he|he
  · have ha:=h.push (a.stop t)
    have hm:=FourCycles.Conjugacy.surrounds_map ha.conjugacy.map hs
    have he':ha.conjugacy.map 0=0:=by change act _ 0+0=0;rw [act_zero,zero_add]
    rw [he'] at hm
    have hp:=h.mark (a.stop t)
    have hd:Tests.At (a.slide t (a.stop t)) 0:=⟨hp.1,h.1.pos.trans_eq hp.2.2.symm,.inr ⟨_,ha.conjugacy.periodic ho,hm⟩⟩
    have hw:=(Duplex.good hd).2
    rw [field_trace,field_det,hp.2.1,hp.2.2,stop,he,h.1.radius] at hw
    exact lt_irrefl _ hw
  rw [stop,he] at hr ho
  exact h.cut_excludes hr ho hs
theorem source (hs:s∈h.line.seen) (ht:t≤s) (hi:0≤a.atTrace a.u t)
    (hu:0<a.atTrace a.u t ∨ t<s):h.line.Works:=by
  let b:=a.twin t
  have hk:s≤a.stop t:=by obtain ⟨_,_,hk⟩:=hs;exact hk.ht.2.le
  have hf (u:ℝ) (he:s≤u):0<b.traceR u (b.saddleRoot u):=by
    rcases (ht.trans he).eq_or_lt with e|e
    · subst u
      have hh:=hu.resolve_right he.not_gt
      exact h.at_trace hh
    exact (h.rail.hub t).ahead (h.rail.hub u) h.rail h.favourite h.2.2.1 e (h.ahead_trace hi)
  exact h.bank.enough hs (fun u hu=>(h.rail.hub u).rises h.rail (hf u hu.1)) (fun _=>h.rejects (hf _ hk).le)
theorem supports (ht:t∈Ioo 0 a.cap) (hh:t∈h.1.route.seen) (hi:0<a.atTrace a.u t):h.line.Works:=by
  obtain ⟨x,G,hG⟩:=hh
  have hm:Tests.At (a.slide t t) 0:=by
    rw [base_slide];exact ⟨(a.mark t).1,h.1.pos.trans_eq (a.mark t).2.2.symm,.inr ⟨G,hG.periodic,hG.pole⟩⟩
  exact h.source (h.marked (h.within ht) hm) le_rfl hi.le (.inl hi)
theorem start (ht:t∈Ioo 0 a.cap) (hu:a.F t∈U) (hn:(sizes (a.F t) 0).2=2):h.line.Chooses (a.F t):=by
  have hw:=h.match_field
  have hp:=hw.regular.mp hu
  have hj:=hw.joined h.direct hp
  have he:=hw.sizes_eq 0
  rw [act_zero,add_zero] at he
  have hh:(sizes (h.line.F t) 0).2=2:=(congrArg Prod.snd he).trans hn
  exact ((Route.ok_of_count (h.within ht) hp hh).chosen hp).prepend hj.symm
omit h in
theorem weak (h:a.Seat 0) (hi:0≤a.atTrace a.u 0) (hv:a.sign<0):h.line.Works:=by
  have hq:=h.1.attracts hv
  have hh:=a.mark 0
  obtain ⟨R,hR,hl⟩:=Hopf.cubic hh.1 hh.2.1 (h.1.pos.trans_eq hh.2.2.symm) hq.ne
  have hc:Continuous (a.slide 0):=by
    apply continuous_pi
    intro i;fin_cases i <;>simp [slide,bias]<;>fun_prop
  have he:Tendsto (fun t=>(a.slide 0 t,(0:Plane))) (𝓝[>] (0:ℝ)) (𝓝 (a.F 0,(0:Plane))):=by
    rw [←a.base_slide];exact ((hc.prodMk continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds
  have hp:0<a.stop 0:=lt_min h.1.size h.ahead
  obtain ⟨t,ht,hnear⟩:=((show ∀ᶠ t in 𝓝[>] (0:ℝ),t∈Ioo 0 (a.stop 0) from Ioo_mem_nhdsGT hp).and
    (he.eventually (hl 1 one_pos))).exists
  have hm:=h.mark t
  obtain ⟨G,hG,_⟩:=(hnear hm.1).2 (mul_neg_of_pos_of_neg (ht.1.trans_eq hm.2.1.symm) hq)
  exact h.source (h.marked ht ⟨hm.1,h.1.pos.trans_eq hm.2.2.symm,.inr ⟨G,hG.1.1.1,hG.1.2.2⟩⟩) ht.1.le hi (.inr ht.1)
end Seat
end Sheet
end Chambers.Sct.Inlet
