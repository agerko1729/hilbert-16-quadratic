import CrestCheck261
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

open Ascend.Basin.Vale (Core Above)
def wins (J:ℝ) (v:Stage):Prop:= (form v.1.1.1).saddleRange → (form v.1.1.1).field.eval v.1.2=0 →
  v.1.1.2.2<v.1.2.2 → ∀ r≥J,Cross (form v.1.1.1) v.1.1.2 r → 0<v.2.2 →
  ∀ (q:Params) (n:Plane),q.saddleRange → n∈q.field.good → 0<n.2 → q.field.trace n<0 →
    next v=central q n → Core q n J → Above q n J

theorem beyond (hp:p.saddleRange) (hm:m∈p.field.good) (hy:0<m.2) (hj:Core p m J)
    (hu:m.2<s.2) (h:d.Test p m s k J):∀ᶠ v in 𝓝 (start p m s k),wins J v:=by
  let A:=start p m s k
  let R:=fun w:Stage×Plane=>d.R w.1.2.2 w.2
  have he:Continuous R:=d.contR.comp (continuous_fst.snd.snd.prodMk continuous_snd)
  have ht (x:Plane):Tendsto R (𝓝 (A,x)) (𝓝 x):=by
    have hh:=he.continuousAt (x:=(A,x))
    have hx:R (A,x)=x:=d.R0 x
    rw [ContinuousAt,hx] at hh;exact hh
  have hb:Tendsto (fun v:Stage=>v.1.1) (𝓝 A) (𝓝 (code p,m)):=continuousAt_fst.fst.tendsto
  have hw:=rail A _ R hb ht hp hm hy hj
  filter_upwards [d.verify hp hm hy hj.1 hu h,hw] with v hv hw hr hs hu r hJ H hv' q n hq hn hy ht hnext hj'
  have hz:vel (next v) 0=0:=by rw [hnext];exact (Ascend.Basin.rotor hn hy).base
  obtain ⟨ho,hi⟩:=d.result hv hr hs hu hJ H hv' hz
  rw [hnext] at ho hi
  exact Lag.barrier hq hn hy ht hj' (guard H) ho hi (fun x hx=>hw x hx r hJ H)
end Bend
end Chambers.Crest