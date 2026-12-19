import SkiesHazelReduction261
import SkiesPoplarPressure261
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
open FourCycles FourCycles.One.Stable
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

namespace Bulge
open Poplar (K amount guard)
open Yew (factor)
variable {v:Flight p}
theorem cap (h:Span p) (hq:0<p.q) (ha:0<a) (hA:p.A≤1+a) (hb:0<b) (hy:0<y) (hs:b≤Rowan.S v y):
    |factor v y|≤K a b y:=by
  have H:0<Yew.speed v y:=v.run_pos hy
  have hh:b*(1+y)^2≤Yew.speed v y:=(le_div_iff₀ (by positivity)).mp hs
  have hj:|y-p.A|≤(1+a)*(1+y):=by
    rw [abs_le];constructor <;>linarith only [hA,h.pos,ha,hy,mul_pos ha hy]
  have hk:|(1+y)*(y-p.A)/Yew.speed v y|≤(1+a)/b:=by
    rw [abs_div,abs_mul,abs_of_pos (add_pos zero_lt_one hy),abs_of_pos H,div_le_div_iff₀ H hb]
    linarith only [mul_le_mul_of_nonneg_left hj (mul_nonneg hb.le (add_pos zero_lt_one hy).le),
      mul_le_mul_of_nonneg_left hh (add_pos zero_lt_one ha).le]
  have hu:factor v y=(1+2*p.q+(1+y)*(y-p.A)/Yew.speed v y)/y:=by unfold factor;ring
  rw [hu,K,abs_div,abs_of_pos hy,div_le_div_iff_of_pos_right hy]
  exact (abs_add_le ..).trans (add_le_add (by rw [abs_of_pos (by positivity)];linarith only [h.sun.right]) hk)
theorem pays (h:Span p) (hq:0<p.q) (ha:0<a) (hA:p.A≤1+a) (hb:0<b) (hy:0<y) (hs:b≤Rowan.S v y):
    guard a b y≤amount v a y:=by
  have hv:=mul_le_mul_of_nonneg_right (cap h hq ha hA hb hy hs) (abs_nonneg (Larch.Dent.cut a y))
  rw [←abs_mul] at hv
  unfold Poplar.guard amount
  linarith only [(abs_le.mp hv).1]

theorem square (hs:0<s)(a:ℝ):∃r>0,∀y:ℝ,r*(1+y+y^2)≤((y-a)^2+s^2)/2:=by
  let r:=min (1/8) (s^2/(8*(1+a^2)))
  have hr:0<r:=lt_min (by norm_num) (by positivity)
  have hl:r≤1/8:=min_le_left _ _
  have he:r*(8*(1+a^2))≤s^2:=(le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨r,hr,fun y=>?_⟩
  have hu:1+y+y^2≤4*((y-a)^2+(1+a^2)):=by nlinarith only [sq_nonneg (y-2*a),sq_nonneg (y-1)]
  linarith only [mul_le_mul_of_nonneg_left hu hr.le,mul_le_mul_of_nonneg_right hl (sq_nonneg (y-a)),he]
theorem universal (h:Area p) (hq:0<p.q) (hc:p.C<0):
    ∃b>0,∃s r:ℝ,0<r∧∀ᶠz in 𝓝 (code p),Span (form z)→∀v:Flight (form z),∀y,0<y→
    b≤Rowan.S v y∧r*(1+y+y^2)≤(y-p.A)^2+s*amount v p.A y:=by
  obtain ⟨b,hb,hS⟩:=Rowan.bound h hq hc
  obtain ⟨s,hs,hg⟩:=Poplar.bulge (show 1<p.A by linarith only [h.large]) b
  obtain ⟨r,hr,hu⟩:=square hs p.A
  have hA:Continuous (fun z:Patch=>(form z).A):=by simp only [Basin.form];fun_prop
  refine ⟨b,hb,s/2,r,hr,?_⟩
  filter_upwards [hS,hA.continuousAt.eventually_lt_const (lt_add_of_pos_left p.A zero_lt_one)] with z hz ha hp v y hy
  refine ⟨hz v y hy,?_⟩
  linarith only [hu y,hg y hy,mul_le_mul_of_nonneg_left (pays hp hp.q h.pos ha.le hb hy (hz v y hy)) hs.le]
end Bulge
end Chambers.Skies.Median.Haven.Hazel