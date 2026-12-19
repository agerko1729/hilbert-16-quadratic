import AscendDuneGladeHeight261
import AscendDuneGladeSpeed261
import AscendDuneGladePress261
import AscendDuneRillVelocity261
import AscendDuneArchDown261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {p : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

open FourCycles (Params)
open Bautin (model)
open Skies.Median (Access)
variable {c:Params} {z:Plane} {b:Bool} {x y : ℝ}
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
local notation "Δ" => Duets.D


namespace Glade
open FourCycles Confinement Restoration One.Stable
open Duets (Cold)
open Gulf (Rail Desk)
variable {p:Params} {a b t s:ℝ}
local notation "idx" => FourCycles.One.index

open Arch.Arc.Loom (Scene Fold Road route)
open Motion (col)
open Joint (loc)
open scoped ContDiff
local notation "bp"=>Ascend.base
variable {a:Scene p m} {k:Fold a x} (r:Road k.value (codeP p)) {v:Plane}
variable {u:Shelf.Site} {w:Shelf.Site×ℝ}

open Stream.Rill (swing wind ed jd speedF total)
open Arch.Arc.Loom.Wall (liftE liftJ pace)
open FourCycles.Variation (κ b₀ lam)

def rise (p:Params) (d:Base):=(2*p.C*p.A+p.e)*d.1+p.A*d.2.1+d.2.2
def yieldG (p:Params) (d:Base):=d.2.2-((1+p.q)*p.t^2*(2*p.A-1)-p.C+Gap p)*d.1
def run (p:Params) (r s:ℝ):=speedF p (wind p s (s*r))
def way (p:Params) (s:ℝ):Plane:=(p.direction.A,p.direction.e-s)
theorem run_eq (h:Sun p) (i s:ℝ):run p i s=(p.direction.A,p.direction.e-s,p.direction.j-b₀ p+s*i):=by
  unfold run speedF
  rw [Stream.Rill.ed_eq h,Stream.Rill.jd_eq h]
  exact congrArg (fun b=>(b,p.direction.e-s,p.direction.j-b₀ p+s*i)) (Stream.Rill.swing_eq h)
theorem weak_rates (h:Rest p) (i:ℝ):rise p (run p i 0)=Ascend.score p/(1+p.A) ∧
    yieldG p (run p i 0)=p.k*(p.θ-p.β):=by
  have he:=Stream.Rill.e_value h.toSun
  unfold total at he
  rw [h.pole,zero_add] at he
  unfold rise yieldG run speedF jd ed wind Stream.Rill.climb Stream.Rill.drift Stream.Rill.tilt Stream.Rill.H total Gap Ascend.score
  dsimp only
  rw [h.flat,h.pole]
  simp only [zero_add,zero_mul,mul_zero,zero_div,add_zero,sub_zero,he]
  have ha:=h.pos
  constructor
  · ring
  field_simp;unfold Params.k;ring

theorem weak_way (w:BasePoint p m) (h:Facet p m x) (hv:p.α=0):
    ∃v:Plane,0<v.1∧let d:=speed r v (codeP p,0)
      rise p d<0 ∧ yieldG p d<0 ∧ Opens p d:=by
  let H:=(w.joined hv).2
  have hA:0<p.direction.A:=by
    rw [←Stream.Rill.swing_eq w.toSun]
    have hz:=w.center hv h.edge h.flat
    unfold swing Stream.hi Params.k at *
    exact sub_pos.mpr ((lt_div_iff₀ (add_pos zero_lt_one w.pos)).mpr (by linarith only [hz]))
  let i:=ratio a x
  have hi:0< i:=ratio_pos a h
  have hn:∀s:ℝ,col a.thread.val (0,run p i s) (loc p x)=0:=by
    have ht:=Arch.still_pivot a.thread w.toSun w.angle H.flat h.edge h.flat
    intro s
    rw [run_eq w.toSun,show (0,p.direction.A,p.direction.e-s,p.direction.j-b₀ p+s*i)=
      (0,Bautin.Sky.Press.V p)-s • shear+(s*i) • bias by simp [Bautin.Sky.Press.V,shear,bias]]
    have hj:0<col a.thread.val bias (loc p x):=a.thread.push h.toSun h.edge h.flat (Load.light _ 0 1 (by simp))
    unfold i ratio col at *
    simp only [map_sub,map_add,map_smul,smul_eq_mul]
    change (fderiv ℝ a.thread.val (loc p x)) (0,Bautin.Sky.Press.V p)=0 at ht
    rw [ht]
    field_simp;ring
  have hh:∀ᶠs in 𝓝 (0:ℝ),rise p (run p i s)<0∧yieldG p (run p i s)<0:=by
    have hr:=weak_rates H i
    have hR:=hr.1.trans_lt (div_neg_of_neg_of_pos (w.short hv h.edge h.flat.ge).1 (add_pos zero_lt_one w.pos))
    have hJ:=hr.2.trans_lt (mul_neg_of_pos_of_neg H.k_pos (sub_neg.mpr (w.angle.trans w.beta)))
    have ha:Continuous (fun s=>rise p (run p i s)):=by simp only [run_eq w.toSun,rise];fun_prop
    have hb:Continuous (fun s=>yieldG p (run p i s)):=by simp only [run_eq w.toSun,yieldG];fun_prop
    exact (ha.continuousAt.eventually_mem (Iio_mem_nhds hR)).and (hb.continuousAt.eventually_mem (Iio_mem_nhds hJ))
  obtain ⟨s,hs,hu,hj⟩:=((show ∀ᶠs in 𝓝[>] (0:ℝ),0<s from eventually_mem_nhdsWithin).and
    (hh.filter_mono nhdsWithin_le_nhds)).exists
  have he:speed r (way p s) (codeP p,0)=run p i s:=by
    apply exact_speed r h _ _ (hn s) <;> simp [run_eq w.toSun,way]
  refine ⟨way p s,hA,?_⟩
  dsimp only
  rw [he]
  refine ⟨hu,hj,hA,?_,?_⟩
  · simp only [cost,κ,H.flat,neg_zero,zero_div,zero_mul,abs_zero,liftE,pace,run_eq w.toSun,div_self hA.ne',one_mul]
    linarith only [mul_pos w.pos hs]
  simp only [liftJ,pace,run_eq w.toSun,div_self hA.ne',one_mul]
  linarith only [mul_pos hs hi]

end Glade

end Chambers.Ascend.Dune
