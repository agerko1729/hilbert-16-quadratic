import SkiesRowanTrack261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Rowan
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
open FourCycles FourCycles.One.Stable
open FourCycles.Confinement (disk_return horiz)
open Vale (Core Under)

variable {b:ℝ}

open Sycamore (Twin Plot Banked Pass)
variable {g:ℝ→Params} {t s:ℝ} {n:ℝ→Plane}
open Motion (col col_reg duration)
open Joint (loc)
open Yew (pull)
open Sycamore (Sequence Minimum yes Arc Weather bill Paid)
open Bautin.Sky.Press (V stem)
variable {a:Base→Plane} {z:Point} {k:Base} {d e:ℝ}

open FourCycles.Variation (κ)
namespace Path
variable (u:Path p a x d e)
def probe (p:Params) (y:ℝ) (w:Sycamore.Arc×ℝ):=w.1.2+w.2*Birch.slide p y
def tick (w:Sycamore.Arc×ℝ):Point×ℝ:=(w.1.1,w.2)
def read (y:ℝ) (w:Sycamore.Arc×ℝ):=bill (u.field w.1.1 w.2) (probe p y w)
theorem drop (h:Area p) (hq:0<p.q) (hy:Paid b p y) (hv:0<v.L p)
    (hg:u.Tangent) (hd:part p y+e*y-d<0):
    ∀ᶠw in 𝓝 ((loc p x,y),(0:ℝ)),0<w.2→w.1∈yes v f b p a→
      0<v.L (u.field w.1.1 w.2)∧Paid b (u.field w.1.1 w.2) (probe p y w):=by
  let z:=(loc p x,y)
  have hu:u.map (loc p x,0)=base p:=congrArg Prod.snd u.begins.self_of_nhds
  have hr:probe p y (z,0)=y:=by simp [probe,z]
  have hp:HasDerivAt (fun t=>probe p y (z,t)) (Birch.slide p y) 0:=by
    change HasDerivAt (fun t=>y+t*Birch.slide p y) _ _
    simpa only [one_mul] using (((hasDerivAt_id' (0:ℝ)).mul_const (Birch.slide p y)).const_add y)
  have hD:=Sycamore.drive h hy.1.1 hg hp hu hr
  have hk:0≤κ p:=div_nonneg (by simpa only [zero_mul] using (le_div_iff₀ (add_pos zero_lt_one h.pos)).mp h.alpha) h.pos.le
  have hh:deriv (fun t=>u.read y (z,t)) 0<0:=by
    refine hD.deriv.trans_lt (div_neg_of_neg_of_pos ?_ (pow_pos (Vale.X_pos h) _))
    exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (Sycamore.inward h hq hy.1) (Sycamore.value h hy))
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sq_nonneg _) hk) hd.le)
  have hP:ContDiffAt ℝ 1 (probe p y) (z,0):=by unfold probe;fun_prop
  have hT:ContDiffAt ℝ 1 tick (z,0):=by unfold tick;fun_prop
  have hB:ContDiffAt ℝ 1 (u.map∘tick) (z,0):=u.smooth.contDiffAt.snd.comp (z,0) (f:=tick) hT
  have hb:(u.map∘tick) (z,0)=base p:=hu
  have hG:ContDiffAt ℝ 1 (u.read y) (z,0):=by
    have hf:=Sycamore.pay_ct (y:=y) h
    rw [←hb,←hr] at hf
    exact hf.comp (z,0) (f:=fun t:Sycamore.Arc×ℝ=>(u.map (tick t),probe p y t)) (hB.prodMk hP)
  have hl:Tendsto (fun w:Sycamore.Arc×ℝ=>code (u.field w.1.1 w.2)) (𝓝 (z,0)) (𝓝 (code p)):=
    tendsto_const_nhds.prodMk_nhds (hb ▸ hB.continuousAt.tendsto)
  filter_upwards [Duets.OneEach.Glow.less hG hh,continuousAt_fst.fst.eventually u.begins,
    hP.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds (hr.symm ▸ hy.1)),
    (v.L_cont.continuousAt.tendsto.comp hl).eventually_const_lt hv] with w hw he hr hh ht hz
  have hf:u.read y (w.1,0)=bill (fit p w.1.1.2) w.1.2:=by simp [read,field,map,probe,he]
  exact ⟨hh,hr,((hw ht).trans_eq hf).le.trans hz.1.bill.2.1,hy.2.2⟩
end Path
end Chambers.Skies.Median.Haven.Rowan