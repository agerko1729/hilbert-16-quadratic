import CorkBand261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet
open Node.Elliptic (Trap)
variable {a:Sheet}
def MildSplit (a:Sheet)(t:ℝ):=OpenShallow (a.F t) ∧
    (Lagoon.Uniform (a.F t) ∨ 0<a.B+t ∧ 0<Laguna.beta (a.F t))
def WarmSplit (a:Sheet):=a.Side ∧ 0<a.sign ∧ a.MildSplit 0
theorem Side.port_down (h:a.Side) (ht:t≤0) (hp:t^2<4*a.Δ) (he:a.MildSplit t)
    (hh:t<0→Trap (reverse (a.F t))):Lagoon.Port (a.F t):=by
  have hr:=h.good.rotor hp
  have hv:=h.good.range t
  rcases he.2 with hb|⟨hb,hm⟩
  · exact ⟨hr,h.good.hp _,h.good.simple _,hv.sector.infty.1,hv.sector.infty.2.2,hb⟩
  have hi:Laguna.Top (a.F t):=by
    refine ⟨hv,by rw [a.pr];exact hb,?_⟩
    rwa [(a.mark _).2.1,(a.mark _).2.2]
  have hz:tr (a.F t) 0=t:=(a.mark _).2.1
  exact hi.down hr (h.good.simple _) (hz.trans_le ht) hm (fun he=>hh (hz.symm.trans_lt he))
theorem WarmSplit.port (h:a.WarmSplit):Lagoon.Port (a.F 0):=
  h.1.port_down le_rfl (by linarith only [h.1.good.pos]) h.2.2 (fun e=>(lt_irrefl _ e).elim)
theorem WarmSplit.clean (h:a.WarmSplit):Hopf.Clean a.ash 0:=by
  have hh:=h.port.flip.thin_sink (h.port.detect (h.1.good.range 0) h.2.2.1) a.ash_level a.ash_mark.ge
  exact hh.clean h.port.flip a.ash_mark (by rw [Lagoon.flip_first];exact neg_neg_of_pos (h.1.good.repels h.2.1))
theorem WarmSplit.ashore (h:a.WarmSplit):a.ashore:=
  h.port.flip.local_sink (h.port.detect (h.1.good.range 0) h.2.2.1) a.ash_level a.ash_mark.ge h.clean.nocircuit
theorem Side.flow (h:a.Side) (ht:t≤0) (hp:t^2<4*a.Δ) (he:∀s∈Icc t 0,a.MildSplit s)
    (hj:JoinedIn U f (reverse (a.F t))) (hm:(sizes (reverse (a.F t)) 0).2≠0) (ho:(field f).cycles.encard=1):
    a.bears f ∧ Lagoon.Moored a.ash:=by
  have hv:=h.good
  have hr:=Lagoon.flip_rotor (hv.rotor hp)
  have hs:=Lagoon.flip_simple (hv.simple t)
  have hd:0<det (reverse (a.F t)) 0:=by rw [Lagoon.flip_det];exact hv.hp t
  have hi:¬badInfinity (reverse (a.F t)):=reverse_infty (by rw [reverse_twice];exact (hv.range t).sector.infty.1)
  have htr:0≤tr (reverse (a.F t)) 0:=by rw [reverse_tr,(a.mark _).2.1];exact neg_nonneg.mpr ht
  have hh:=Sct.trapped (regular_forced hj.target_mem hr.base hm) hr hd
  apply hv.dock ht _ hj ho
  intro s hu
  have hy:s^2<4*a.Δ:=by linarith only [hp,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu.1) (add_nonpos hu.2 ht)]
  have hg:=Lagoon.advance (neg_nonneg.mpr (sub_nonpos.mpr hu.1)) (Lagoon.reversed (a.shift s t))
  have hk:=hh.motion hr (leading_of_good_infinity hi) hs hd htr (Lagoon.flip_rotor (hv.rotor hy)) hg
  exact ⟨h.port_down hu.2 hy (he s hu) (fun _=>hk),(he s hu).1⟩
def CoveS (a:Sheet):=a.Side ∧ 0<a.atTrace a.u 0
def BayS (f:Coeff):=∃a:Sheet,a.CoveS ∧ a.bears f
theorem Side.south (h:a.Side) (he:0<a.atTrace a.u t):a.MildSplit t:=by
  obtain ⟨ha,hb⟩:=h.sink_bounds he
  exact ⟨ha,.inr ⟨h.bottom he,hb⟩⟩
theorem CoveS.warm (h:a.CoveS):a.WarmSplit:=⟨h.1,h.1.sink_sign h.2,h.1.south h.2⟩
theorem Side.cove (h:a.Side) (ht:t≤0) (hp:t^2<4*a.Δ) (he:0<a.atTrace a.u t)
    (hj:JoinedIn U f (reverse (a.F t))) (hm:(sizes (reverse (a.F t)) 0).2≠0) (ho:(field f).cycles.encard=1):BayS f:=by
  have hx:∀s,t≤s→0<a.atTrace a.u s:=fun s hs=>he.trans_le (add_le_add_right hs _)
  exact ⟨a,⟨h,hx 0 ht⟩,(h.flow ht hp (fun s hs=>h.south (hx s hs.1)) hj hm ho).1⟩
end Sheet
end Chambers.Sct.Inlet
