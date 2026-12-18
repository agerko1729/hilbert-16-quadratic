import SctJumpWell261
import AscendUpperPeriod261

/-! The lower half-plane can lose simplicity
    without affecting contact tests in the upper. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Limit
theorem cardinal_fixed {f:Coeff} (hfin : (zeros f).Finite) (hi : ¬badInfinity f): (fixed f).Finite:=by
  obtain ⟨hl,hd⟩ := (infinity_regular_iff f).mp hi
  have hf' := hfin.image Lift.up
  have hd' := (finite_of_encard_eq_coe (count_dirs hd)).biUnion
    (fun s _ => finite_pair (rep s))
  refine (hf'.union hd').subset ?_
  rintro z ⟨hm,hz⟩
  rcases eq_or_lt_of_le hm.2 with h|h
  · right
    have he : z = (z.1,0) := Prod.ext rfl h.symm
    have hp : z.1.1^2 + z.1.2^2 = 1 := by simpa [← h] using hm.1
    rw [he] at hz
    obtain ⟨hn,hr⟩ := boundary_zero hp hz
    obtain ⟨s,t,ht,hh⟩ := has_rep _ hn
    rw [hh,ang_scale] at hr
    have hd'' : s ∈ dirs f := (mul_eq_zero.mp hr).resolve_left (pow_ne_zero _ ht)
    exact mem_iUnion₂.mpr ⟨s,hd'',hm,t,Prod.ext hh h.symm⟩
  · exact .inl ⟨_,(finite_zero h.ne' hz).2,Lift.up_affine hm h⟩

end Chambers.Limit

namespace Chambers.Sct.Jump
open FourCycles (Params)
variable {v : Site} {p : Params} {f : Coeff} {m : Plane}
theorem chart (h : (decode v).indefinite) : Chart.Form (F v):=
  ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,.inl ⟨h.2.2.1,h.2.2.2,h.2.1⟩⟩
theorem tag (h : (decode v).indefinite) : leadingTag (F v)=0:=
  ((chart h).tags.resolve_right (fun he=>h.2.2.2.not_gt he.1)).2.2.2
theorem usable (h : (decode v).indefinite) : Projection.Usable (F v):=by
  have ha:=h.1
  have hb:=h.2.1
  have hc:=h.2.2.1
  refine ⟨by rw [(chart h).result];exact (mul_pos hc hb).ne',?_,?_⟩
  · simpa [Projection.slope,F,Bautin.model] using hc.ne'
  have hd : (decode v).q*((decode v).A/(1+2*(decode v).q))≠0:=by positivity
  simpa [Projection.l,Projection.r,F,Bautin.model] using hd
theorem few (h : (decode v).indefinite) : (zeros (F v)).Finite:=by
  classical
  by_contra hn
  obtain ⟨s,hs,hc⟩:=(show (zeros (F v)).Infinite from hn).exists_subset_card_eq 5
  have ht:=Projection.card_bound (usable h) (S:=s) (fun _ hx=>hs hx)
  omega

def roof:Set Space:={s|0≤s.1.2}
theorem closed_roof:IsClosed roof:=isClosed_le continuous_const continuous_fst.snd
theorem track (h : (decode v).indefinite) (hr : ∀ n,vel (F v) n=0 → det (F v) n<0 → 0<n.2)
    {z : ℝ→Space} (hz : Limit.connection (F v) z) (t:ℝ): z t∈roof:=by
  obtain ⟨N,b,c,e⟩:=hz
  have hi:=N.interior (infinite_good h) (by rw [tag h];norm_num)
  have hw:=hi b (N.knot_mem e.left)
  have hb:=N.isSaddle e.left
  have hd:=(hb.2.2.resolve_right (fun h=>hw.ne' h.1)).2
  have hy:=hr _ (finite_zero hw.ne' hb.2.1).2 hd
  have he : 0<b.1.2:=(div_pos_iff_of_pos_right hw).mp hy
  obtain ⟨s,hs,hs'⟩:=((eventually_lt_atBot t).and (e.start.fst_nhds.snd_nhds.eventually_const_lt he)).exists
  have hk : 0<(z t).1.2:=by
    apply FourCycles.Excursion.upcross (f:=fun u=>(z u).1.2) hs (fun u _=>(e.orbit.Y u).differentiableAt) _ hs'.le
    intro u _ hu
    have hw:=hi _ (N.track_mem e u)
    have ha:=h.1
    have hq:=h.2.2.1
    rw [(e.orbit.Y u).deriv]
    simp [compact,hom,F,Bautin.model,hu]
    positivity
  exact hk.le
theorem Well.saddles (h : Well (decode v)) (he : vel (F v) m=0) (hd : det (F v) m<0) : 0<m.2:=by
  rcases lt_or_gt_of_ne (height h.mode m he) with hx|hx
  · exact (hd.ne (h.lower hx he)).elim
  exact hx
theorem Well.top (h : Well (decode v)) (he : vel (F v) m=0) (hm : 0≤m.2) : det (F v) m≠0:=by
  obtain ⟨b,_,_,_,hd,_,_,_,hs⟩:=FourCycles.Confinement.limiting_mark _ h.bound
  change det (Bautin.model _) m≠0;rw [←Ascend.determinant]
  by_cases e:m=b
  · exact e.symm ▸ hd.ne'
  exact (hs m hm e ((Ascend.evalu ..).trans he)).ne
end Chambers.Sct.Jump
