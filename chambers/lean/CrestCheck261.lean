import CrestClose261
import CrestCover261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Crest
open FourCycles (Params Loop)
open Ascend.Basin (Area Patch code form)
open Chambers.Affine
variable {p:Params} {s z:Plane} {L:Loop p.field} {M:ℝ}
open Wheel Strand.March
variable {f:Coeff} {x:Plane} {G:Set Plane} {r:ℝ}
open Ascend.Basin.Turn
open FourCycles (Surrounds launch)
open FourCycles.One.Stable (Cross)
open ChamberFlightRadius (euclid diameterPair)
variable {m:Plane} {J:ℝ}
open scoped ContDiff
variable {k:Coeff}
namespace Bend
variable (d:Bend) {u:ℝ}
variable {y:Plane}

def screen (J:ℝ) (v:Stage):=∀ x y a,a∈Icc (0:ℝ) 1 → (v.1,y)∈occurs J →
  d.R v.2.2 x=a • y → 0<v.2.2 → vel (next v) 0=0 → 0≤spin (past v) (d.R v.2.2 x) →
  (a=1 → d.Raised (v,(x,0))) ∧ Fired (v,(x,0))
theorem verify (hp:p.saddleRange) (hm:m∈p.field.good) (hy:0<m.2) (hj:0<J)
    (hu:m.2<s.2) (h:d.Test p m s k J):∀ᶠ v in 𝓝 (start p m s k),d.screen J v:=by
  obtain ⟨K,M,hK,hM⟩:=cover (J:=J) hp (hy.trans hu) hu
  let T:Set (Key×Key):=((rays K∪d.K)×ˢIcc (-M) M)×ˢ(K×ˢIcc 0 1)
  have hT:IsCompact T:=(((compact_rays hK).union d.compact).prod isCompact_Icc).prod (hK.prod isCompact_Icc)
  have ha:∀ᶠ v in 𝓝 (start p m s k),∀ w∈T,d.pass J (v,w):=by
    apply hT.eventually_forall_of_forall_eventually
    rintro ⟨⟨x,u⟩,y,r⟩ hw
    exact d.near_trial h hm hy hj hw.2.2
  filter_upwards [ha,continuousAt_fst.eventually hM] with v hv he x y a hr hx hl ht hz hb
  obtain ⟨hky,hsy⟩:=he.2 y hx
  have hw:spread M v.1.2 (d.R v.2.2 x+v.1.1.2):=by rw [hl];exact shape hsy he.1 hr
  have hs: (form v.1.1.1).field.eval v.1.1.2=0:=by obtain ⟨_,_,_,_,_,H,_⟩:=hx;exact H.zero
  obtain ⟨u,hu,hh,hx',hc⟩:=plot hx.2.1 hs hw
  have hk:d.R v.2.2 x∈rays K:=⟨(a,y),⟨hr,hky⟩,hl.symm⟩
  have hc':d.possible J (v,((x,u),(y,a))):=⟨subset_closure hx,hl,hh.le,hx',hc⟩
  exact hv ((x,u),(y,a)) ⟨⟨d.pre hk,hu⟩,hky,hr⟩ hc' hh ht hz hb

theorem result {v:Stage} (hv:d.screen J v)
    (hr:(form v.1.1.1).saddleRange) (hs:(form v.1.1.1).field.eval v.1.2=0) (hu:v.1.1.2.2<v.1.2.2)
    (hj:J≤r) (H:Cross (form v.1.1.1) v.1.1.2 r) (ht:0<v.2.2) (hz:vel (next v) 0=0):
    Lag.Breaks (d.stretch v.2.2) (next v) (past v) (ringSet H) ∧
      (d.stretch v.2.2).pushes (next v) (ringSet H):=by
  have he (x:Plane) (hx:x∈ringSet H):(v.1,x)∈occurs J:=⟨hr,hs,hu,r,hj,H,hx⟩
  have hg:Guard (past v) (ringSet H):=guard H
  constructor
  · intro x hx
    change d.R v.2.2 x∈rim (ringSet H) at hx
    exact (hv x _ 1 ⟨zero_le_one,le_rfl⟩ (he _ hx.1) (one_smul _ _).symm ht hz (hg.nonneg hx)).1 rfl
  intro x hx
  change d.R v.2.2 x∈closure (inner (ringSet H)) at hx
  obtain ⟨⟨a,y⟩,⟨ha,hy⟩,he'⟩:=sub_rays hg hx
  exact (hv x y a ha (he y hy) he'.symm ht hz (hg.closed_spin hx)).2
end Bend
end Chambers.Crest