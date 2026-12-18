import AscendSaturated261
import AscendIndefinite261

/-! Necessary low-index and residue inequalities for a saturated
strong nest in the degree-zero three-direction sector. -/
open Set
noncomputable section
namespace Chambers.Ascend
open FourCycles One.Stable Confinement
variable {p : Params} {m : Plane}

theorem Stack.occupied (s : Stack p m) : m∈p.field.marks :=
  ⟨_,strong_orbit s.low.periodic s.low.zero (horiz p) s.strong s.low.surrounds⟩

theorem Stack.short_flight (s : Stack p m) (hp : p.saddleRange) :
    ∃ v : Saddle.Flights p, v.e.duration≤v.i.duration := by
  have hh := disk_return s.mid.periodic s.mid.surrounds s.mid.zero (horiz p) s.mid.ray.pos s.mid.launch_mem
  have ha (x : ℝ) (hx : x∈Icc s.l s.c) := hh x ⟨s.low.ray.pos.trans_le hx.1,hx.2⟩
  have h₀ : Confinement.delta p.field m s.l=0 := sub_eq_zero.mpr s.low.fix
  have h₁ : Confinement.delta p.field m s.c=0 := sub_eq_zero.mpr s.mid.fix
  obtain ⟨x,hx,hv,hd⟩ := find_cross false (f:=Confinement.delta p.field m) s.lc
    (fun t ht => ((ha t ht).regular s.low.zero).1.sub analyticAt_id) ⟨h₀.ge,h₁.le⟩
  have v : Cross p m x := ⟨s.low.zero,s.low.pos,ha x hx,sub_eq_zero.mp hv⟩
  obtain ⟨G,hg,hr⟩ := v.ray.orbit v.zero v.fix
  have he : launch m x∈G∩markRay m := hg.symm ▸ mem_singleton _
  have hv := periodic_inside hr.periodic s.good (horiz p) he.1
  have hu := upper_orbit hr.periodic hv v.zero v.pos
  change deriv (Confinement.delta p.field m) x≤0 at hd
  rw [delta_eq v.ray v.zero] at hd
  obtain ⟨_,_,d,he⟩ := Saddle.flights_of_return hp hu hr
  refine ⟨d.paired hp,?_⟩
  rw [he,sub_nonpos,←Real.exp_zero,Real.exp_le_exp,sub_nonpos] at hd
  exact hd

theorem Stack.indefinite_sink (s : Stack p m) (hp : p.indefinite) :
    p.field.trace m<0 ∧ 0<p.α := by
  have h := p.saddleRange_of_cases (.inl hp)
  rcases Params.sign_of_upper_mark h s.low.pos s.occupied with hs|hs|hs
  · exact hs
  · exact (s.strong hs.1).elim
  have hr := s.count.trans (ChamberInputs.indefinite_count hp s.low.pos hs.1)
  norm_num at hr

theorem Stack.high_false (s : Stack p m) (hp : p.indefinite) (hq : 1/3<p.q)
    (he : p.nonexceptional) : False := by
  obtain ⟨ht,ha⟩ := s.indefinite_sink hp
  obtain ⟨v,hv⟩ := s.short_flight (p.saddleRange_of_cases (.inl hp))
  have hm : p.field.attractingFocus m := ⟨s.good,ht⟩
  have hh := s.count.trans (ChamberInputs.high_sink_unique hp hq he ha v hv hm s.low.pos)
  norm_num at hh

theorem Stack.strict (s : Stack p m) (hp : p.indefinite) (hq : p.q<1/3) : p.admissible := by
  obtain ⟨ht,ha⟩ := s.indefinite_sink hp
  obtain ⟨v,hv⟩ := s.short_flight (p.saddleRange_of_cases (.inl hp))
  have hb := lt_of_not_ge fun h => hv.not_gt (v.duration_order hp ha h)
  have hθ := Saddle.theta_pos p hp
  have hs : Saddle.SinkRange p := ⟨hp.1,hp.2.2.1,sub_pos.mpr hp.2.2.2,ha,hθ,hb⟩
  exact ⟨hp.1,⟨hp.2.2.1,hq,hp.2.1.ne',hθ⟩,hs.strict hv hq⟩

end Chambers.Ascend
