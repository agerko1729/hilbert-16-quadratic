import ShoalMidSplit261

/-! A broken positive-trace homoclinic
    on the positive side of the measured
    gap produces a periodic orbit visiting
    every prescribed saddle neighborhood. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {a:Site→Plane} {x y z:ℝ} {c:Knot v}
variable {p:Params}
open ChamberTimeIntegral (Column)
open ChamberEndpointVariation (Family move)

open Strand (Fan)
variable {v:Site} {c:Knot v}
namespace Spectacle
variable {p:Board v c} {b:Spectacle v p} {w:Site} {x:Plane} {L M R:ℝ}

variable {s:b.Signal}
theorem Signal.Uniform.high (h:s.Uniform L M R w) (hl:0<L) (hz:b.Zone L M R w x)
    (hh:p.gap w*b.B.W (p.spot w) b.l<L*(b.B.d (p.spot w,x)*b.B.e (p.spot w,x))):0<s.jump w x:=by
  have ht:=h.band.outer_gain hz.1
  have hv:=Real.one_le_exp (mul_nonneg h.band.pos.le (h.band.op hz.1).pos.le)
  have h₀:0≤b.B.d (p.spot w,x)*b.B.e (p.spot w,x):=
    (mul_pos (sub_pos.mpr hz.1.2.1) (sub_pos.mpr hz.1.2.2)).le
  have hp:=hh.trans_le (mul_le_mul_of_nonneg_left ((le_mul_of_one_le_left h₀ hv).trans ht) hl.le)
  rw [←mul_assoc] at hp
  exact (sub_pos.mpr ((mul_lt_mul_iff_left₀ h.band.width_pos).mp hp)).trans (h.more hz)
theorem enough {T:ℝ} (ht:0<T) (hy:b.l<(p.spot v).2.2-T) (hL:0<L):
    ∀ᶠ w in 𝓝 v,p.gap w*b.B.W (p.spot w) b.l<L*(b.B.d (p.spot w,b.mid w T)*b.B.e (p.spot w,b.mid w T)):=by
  have h:=b.near.self_of_nhds
  have hi:=h.middle ht hy
  have he:=h.gaps (x:=b.mid v T) (Ioo_subset_Icc_self hi.1)
  have hc:ContinuousAt (fun w:Site=>(p.spot w,b.mid w T)) v:=
    p.analytic_spot.continuousAt.prodMk ((mid_at_v h ⟨hy.le,sub_le_self _ ht.le⟩).comp
      (f:=fun w:Site=>(w,T)) (x:=v) (continuousAt_id.prodMk continuousAt_const))
  have ha:ContinuousAt (fun w:Site=>p.gap w*b.B.W (p.spot w) b.l) v:=
    p.analytic.continuousAt.mul (h.width_reg.comp p.analytic_spot.continuousAt)
  have hb:ContinuousAt (fun w:Site=>L*(b.B.d (p.spot w,b.mid w T)*b.B.e (p.spot w,b.mid w T))) v:=
    continuousAt_const.mul ((he.1.mul he.2).comp (f:=fun w:Site=>(p.spot w,b.mid w T)) (x:=v) hc)
  apply ha.eventually_lt hb
  rw [p.zero,zero_mul]
  exact mul_pos hL (mul_pos (sub_pos.mpr hi.2.1) (sub_pos.mpr hi.2.2))
end Spectacle

theorem Board.emits (p:Board v c) {P:Set Plane} (hp:P∈𝓝 (p.S.a v)):
    ∀ᶠ w in 𝓝 v,0<p.gap w → ∃ G,(decode w).field.PeriodicOrbit G ∧ (G∩P).Nonempty:=by
  obtain ⟨b⟩:=p.scene
  obtain ⟨s⟩:=b.signal
  obtain ⟨L,M,R,hL,_,hR,he⟩:=s.bounds
  obtain ⟨T,hT,ht⟩:=Spectacle.young (M:=M) (b:=b) hp hL hR
  have hh:=ht.self_of_nhds T ⟨hT,le_rfl⟩
  filter_upwards [he,ht,Spectacle.enough (b:=b) hT hh.1 hL] with w he ht hs hg
  exact he.emit hT hR ht hg (he.high hL (ht T ⟨hT,le_rfl⟩).2.1 hs)

end Chambers.Sct.Jump.Shoal
