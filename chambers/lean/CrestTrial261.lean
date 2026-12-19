import CrestSignal261
import CrestTrack261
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

def Test (p:Params) (m s:Plane) (k:Coeff) (J:ℝ):Prop:=
  ∀ x∈track p m s J, ∀ u, 0≤high m s x → width m s x=high m s x*u →
    vel (central p m) x=high m s x • vec p s (x+m) u →
      ContDiffAt ℝ 1 d.B x ∧ 0<wedge (d.effect (central p m) k 0 x) (vec p s (x+m) u)

abbrev Trial:=Stage×(Key×Key)
def state (w:Trial):State:=(w.1,w.2.1)
theorem state_cont:Continuous state:=continuous_fst.prodMk continuous_snd.fst
def sample (w:Trial):Pair×Plane:=(w.1.1,w.2.2.1)
theorem sample_cont:Continuous sample:=continuous_fst.fst.prodMk continuous_snd.snd.fst
def possible (J:ℝ) (w:Trial):Prop:=sample w∈closure (occurs J) ∧
  d.image (state w)=w.2.2.2 • w.2.2.1 ∧ d.stripe (state w)
theorem closed_possible (J:ℝ):IsClosed {w | d.possible J w}:=
  (isClosed_closure.preimage sample_cont).inter ((isClosed_eq (d.image_cont.comp state_cont)
    (continuous_snd.snd.snd.smul continuous_snd.snd.fst)).inter (d.closed_stripe.preimage state_cont))

def pass (J:ℝ) (w:Trial):=d.possible J w → 0<d.height (state w) → 0<w.1.2.2 →
  vel (next w.1) 0=0 → 0≤spin (past w.1) (d.image (state w)) →
    (w.2.2.2=1 → d.Raised (state w)) ∧ Fired (state w)
theorem proof_at_edge (h:d.Test p m s k J) (hx:x∈track p m s J) (hw:d.stripe (start p m s k,(x,u))):
    ContDiffAt ℝ 1 d.B x ∧ 0<wedge (d.pressure (start p m s k,(x,u))) (d.speed (start p m s k,(x,u))):=by
  simp only [stripe,height,shift,speed,image,start,R0] at hw
  obtain ⟨hc,hd⟩:=h x hx u hw.1 hw.2.1 hw.2.2
  refine ⟨hc,?_⟩
  simp only [pressure,speed,image,start,R0];exact hd

theorem turning {w:State} (h:0<spin (next w.1) w.2.1):Fired w:=by
  intro _ a ha
  change 0<wedge _ (left w) at h
  rw [ha] at h
  have he:wedge w.2.1 (a • w.2.1)=0:=by simp [wedge];ring
  exact (h.ne' he).elim

theorem live {w:State} (hf:Rotor (next w.1)) (h:w.2.1=0 ∨ 0<spin (next w.1) w.2.1):
    ∀ᶠ z in 𝓝 w, vel (next z.1) 0=0 → Fired z:=by
  rcases h with he|he
  · have hh:=small hf
    rw [show (next w.1,(0:Plane))=(next w.1,w.2.1) by rw [he]] at hh
    have hc:Continuous (fun w:State=>(next w.1,w.2.1)):=(next_cont.comp continuous_fst).prodMk continuous_snd.fst
    filter_upwards [hc.continuousAt.eventually hh] with z hz hg hn
    exact turning (hz hg hn) hn
  have hg:Continuous (fun w:State=>spin (next w.1) w.2.1):=
    (continuous_snd.fst.fst.mul left_cont.snd).sub (continuous_snd.fst.snd.mul left_cont.fst)
  exact (hg.continuousAt.eventually_const_lt he).mono fun z hz _=>turning hz
end Bend
end Chambers.Crest