import InletRide261
import InletBay261

/-! Downward horizontal shears supply a strict compact
    barrier, including at the weak endpoint. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet
open Node.Elliptic (Trap)
variable {a:Sheet}
theorem Valid.retreat (h:a.Valid) (ht:t∈h.route.seen) (hs:0<s) (he:s<t):s∈h.route.seen:=by
  obtain ⟨x,K,hK⟩:=ht
  have hi:s∈h.route.interval:=⟨hs,he.trans hK.ht.2⟩
  obtain ⟨g,H,hH,_,hr,hp⟩:=hK.inside hi he
  obtain ⟨G,hG,_,hm⟩:=hH.pull_orbit (h.route.rotor _ hi) hr hp (h.route.trace _ hi) (h.hp s) (h.finite s)
  obtain ⟨y,hy⟩:=h.route.crossing hi hG hm
  exact ⟨y,G,hy⟩
theorem Seat.trapped (h:a.Seat 0) (ht:0≤a.atTrace a.u 0) (hp:Trap (a.F 0)):Has (a,0):=by
  have hh:=hp.birth h.1.weak (h.1.hl 0) (h.1.simple 0) (h.1.hp 0)
  have hc:Continuous (a.slide 0):=by apply continuous_pi;intro i;fin_cases i <;>simp [slide,bias]<;>fun_prop
  have he:Tendsto (a.slide 0) (𝓝[>] (0:ℝ)) (𝓝 (a.F 0)):=by
    rw [←a.base_slide];exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hs:0<a.stop 0:=lt_min h.1.size h.ahead
  obtain ⟨s,hs,hnear⟩:=((show ∀ᶠ s in 𝓝[>] (0:ℝ),s∈Ioo 0 (a.stop 0) from Ioo_mem_nhdsGT hs).and (he.eventually hh)).exists
  have hm:=h.mark s
  obtain ⟨G,hG,hK⟩:=(hnear ⟨hm.1,hs.1.trans_eq hm.2.1.symm⟩).self_of_nhds hm.1
  exact ⟨h,h.source (h.marked hs ⟨hm.1,h.1.pos.trans_eq hm.2.2.symm,.inr ⟨G,hG,hK⟩⟩) hs.1.le ht (.inr hs.1)⟩
theorem Seat.inside (h:a.Seat 0) (ht:0<a.atTrace a.u 0):a.Inside ∧ a.bar<a.u:=by
  rw [a.rateU] at ht
  have hu:=pos_of_mul_pos_right ht (sub_nonneg.mpr h.2.1.2.1.le)
  have hh:a.Inside:=by
    refine ⟨h.1.1,h.2.1.2.2,h.1.sorted.2.1,?_⟩
    unfold Ux at hu
    linarith only [hu,mul_pos (add_pos one_pos h.1.1.1) (sub_pos.mpr h.2.1.2.1)]
  refine ⟨hh,max_lt ?_ ?_⟩
  · rw [hh.rate] at hu;exact sub_pos.mp (pos_of_mul_pos_right hu hh.hn.le)
  exact sub_neg.mp (neg_of_mul_neg_right (hh.chord.symm.trans_lt h.2.2.2) hh.hR.le)
theorem Dock.bay (h:Dock (a,0) f) (ht:0<a.atTrace a.u 0) (hp:Trap (a.F 0)):Bay f:=by
  have ha:a.Seat 0:=h.choose
  have hn:a.sign≤0:=le_of_not_gt fun he=>(ha.1.needs_split he hp).1.not_gt (one_pos.trans ha.2.1.2.2)
  obtain ⟨hi,hu⟩:=ha.inside ht
  let F:=fun s=>(a.place s,(0:ℝ))
  have hc:Continuous F:=by unfold F place;fun_prop
  have hd:Tendsto F (𝓝[<] a.u) (𝓝 (a,0)):=(hc.tendsto _).mono_left nhdsWithin_le_nhds
  obtain ⟨x,hx,hg⟩:=((show ∀ᶠ x in 𝓝[<] a.u,x∈Ioo a.bar a.u from Ioo_mem_nhdsLT hu).and (hd.eventually h.near)).exists
  have hs:(a.place x).South:=⟨hi,⟨hx.1,hx.2.trans ha.2.1.2.1⟩,(hi.down hx.1.le hx.2 ha.2.1.2.1).trans_le hn⟩
  exact ⟨_,hs,hg hs.seat⟩
theorem Seat.before (h:a.Seat t) (hs:s∈Icc 0 t):a.Seat s:=by
  refine ⟨h.1,h.2.1,hs.1,?_⟩
  have hh:=h.2.2.2
  unfold σ at *;linarith only [hh,hs.2]
theorem Dock.land (h:Dock (a,t) f) (hi:t∈h.choose.1.route.seen) (ht:0<a.atTrace a.u 0):Bay f:=by
  have hh:a.Seat t:=h.choose
  have hp:=hh.1.trap_of_seen hi
  let F:=fun r:ℝ=>(a,r)
  have hc:Continuous F:=continuous_const.prodMk continuous_id
  have hs:∀x∈F '' Icc 0 t,Has x:=by
    rintro _ ⟨s,hs,rfl⟩
    have he:=hh.before hs
    rcases hs.1.eq_or_lt with e|e
    · subst s;exact he.trapped ht.le hp
    have hg:s∈he.1.route.seen:=by
      rcases hs.2.eq_or_lt with he|he
      · subst s;exact hi
      exact hh.1.retreat hi e he
    have hA:0<a.atTrace a.u s:=by unfold atTrace at *;linarith only [ht,e]
    have hw:s∈Ioo 0 a.cap:=by obtain ⟨_,_,hh⟩:=hg;exact hh.ht
    exact ⟨he,he.supports hw hg hA⟩
  have hg:Dock (a,0) f:=h.transfer (isPreconnected_Icc.image F hc.continuousOn) hs
    ⟨t,⟨hh.2.2.1,le_rfl⟩,rfl⟩ ⟨0,⟨le_rfl,hh.2.2.1⟩,rfl⟩
  exact hg.bay ht hp
end Sheet
end Chambers.Sct.Inlet
