import SkiesHazelWind261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Hazel
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Ascend.Shelf (grade)
variable {v:Deck} {p:Params} {f:Coeff} {x y:ℝ}
local notation "δ" => FourCycles.Confinement.delta
open ChamberWeakBound (X)
open Dune (Rest Sun)
open Larch (Bank Proper Sap Grove)

variable {m:Plane} {I J L R:ℝ}
open FourCycles
open FourCycles.Confinement (disk_return horiz)
open Vale (Core Under)

variable {b:ℝ}

open Sycamore (Twin Plot Banked Pass)
variable {g:ℝ→Params} {t s:ℝ} {n:ℝ→Plane}

variable {r u:ℝ}

variable {d:ℝ}

open Holly (Span Vessel Band Touch)
open Ash.March (matchAt)
open Bautin.Sky (Flight off dip res)
open Dune.Course (Lift)
open FourCycles.Variation (κ)
open Bautin.Sky.Press (stroke V levy)
variable {c:Params} {z:Data} {a:ℝ}

open Dune.Course (precedes pace pace_same)
open Bautin.Sky.Pull (recoil edited)
structure Track (g:ℝ→Params) (d:Data) (t:ℝ):Prop where
  q:∀x,(g x).q=(g t).q
  ne:d.1≠0
  A:HasDerivAt (fun s=>(g s).A) d.1 t
  C:HasDerivAt (fun s=>(g s).C) d.2.1 t
  e:HasDerivAt (fun s=>(g s).e) d.2.2.1 t
  j:HasDerivAt (fun s=>(g s).j) d.2.2.2 t
def freeze (g:ℝ→Params) (t x:ℝ):Params:={g x with C:=(g t).C}
theorem Track.frozen (h:Track g z t):Dune.Course.Track (freeze g t) (bare z) 1 t:=by
  refine ⟨h.q,fun _=>rfl,h.ne,zero_lt_one,?_,?_,?_⟩
  · rw [one_mul];exact h.A
  · rw [one_mul];exact h.e
  rw [one_mul];exact h.j
theorem Track.paceD (h:Track g z t):HasDerivAt (pace g (bare z) t) 1 t:=h.frozen.paceD
theorem Track.trend (h:Track g z t) {w:Flight (g t)} (l:Lift w) (hr:0<r)
    (he:∀y,0<y → r*(1+y+y^2)≤l.act (bare z) y+z.2.1*y^2):
    ∀ᶠx in 𝓝[<] t,∀y,0<y→l.load (g x) (pace g (bare z) t x) y<0:=by
  let F:=freeze g t
  let j:=pace g (bare z) t
  have hc:=h.paceD
  have hu:HasDerivAt (fun x=>(g x).C-(g t).C-j x*z.2.1+j x*r) r t:=by
    apply (((h.C.sub_const _).fun_sub (hc.mul_const _)).fun_add (hc.mul_const _)).congr_deriv
    ring
  have hC:=precedes hu hr (by simp [j])
  obtain ⟨B,hB⟩:=l.bounded
  obtain ⟨M,_,hM⟩:=Bautin.Sky.Pull.upper_rem (g t) (bare z) B
  have hk:=h.frozen.press hr M 1
  filter_upwards [hk,hC] with x hx hb y hy
  change j x<0 ∧ 1*((F x).e-(g t).e-j x*(bare z).2.1)+j x*r<0 ∧
    1*((F x).j-(g t).j-j x*(bare z).2.2)+j x*r+(j x)^2*M<0 at hx
  have hf:l.load (g x) (j x) y=l.load (F x) (j x) y+((g x).C-(g t).C)*y^2:=by
    unfold Lift.load F freeze res Flight.run off dip Bautin.Sky.g Params.k;dsimp;ring
  have ha:(F x).A=(g t).A+j x*(bare z).1:=h.frozen.height x
  rw [hf,l.press (c:=F x) (h.q x) rfl ha hy]
  linarith only [mul_neg_of_neg_of_pos hx.2.1 hy,hx.2.2,mul_neg_of_neg_of_pos hb (sq_pos_of_pos hy),
    mul_le_mul_of_nonneg_left (hM _ _ _ hy (hB y hy).1 (hB y hy).2) (sq_nonneg (j x)),
    mul_le_mul_of_nonpos_left (he _ hy) hx.1.le]
end Chambers.Skies.Median.Haven.Hazel