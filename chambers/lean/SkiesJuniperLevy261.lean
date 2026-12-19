import SkiesJuniperThrust261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Juniper
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.Variation (κ b₀)
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight)
open Ascend.Joint
open Ascend.Motion (col)
open Bautin.Sky.Press (V)
open FourCycles
open Yew (pull mass)
variable {m:Maps} {p:Params} {D:Point→ℝ} {u:Point} {x y d e:ℝ}

variable {t:ℝ}


open Holly (Span)


open ChamberWeakBound (X)
open Motion (Q)
open Sycamore (price bend velocity)
open Birch (slide damping)
variable {a:Base→Plane}

theorem forward (h:Area p) (hy:y∈Ioo (0:ℝ) 1):bend p y<0:=by
  have ha:=h.pos
  have hY:=hy.1
  have ha':=add_pos ha hY
  have hb:=add_pos zero_lt_one ha
  have hk:2<p.k*(1+p.A):=by
    unfold Params.k;linarith only [h.high,h.large,mul_pos (sub_pos.mpr h.high) h.pos]
  have hs:slide p y*(1+p.A)<y:=by
    unfold Birch.slide;field_simp;linarith only [h.large,hY]
  have he:(1+p.A)*(p.A+y)*bend p y=
      -p.k*(1+p.A)+2-3*y+(1+p.A)*((V p).1+slide p y):=by
    unfold bend damping Birch.slide
    field_simp;ring
  apply neg_of_mul_neg_right _ (mul_pos hb ha').le
  rw [he]
  linarith only [hs,hY,hk,mul_neg_of_pos_of_neg hb (Bautin.Sky.Press.stem h)]
def gain (p:Params) (y:ℝ) (k:Base):=Basin.speed p y k-velocity p y*slide p y
theorem gain_pull (h:Area p) (hy:y∈Ioo (0:ℝ) 1) (hv:well p y<0)
    (hk:0≤κ p) (hs:0≤part p y+e*y-d):gain p y (-(pull p d e).2)<0:=by
  have hh:=Sycamore.combine h hy.1
  have hg:=mul_pos_of_neg_of_neg (forward h hy) hv
  have ht:=mul_nonneg (mul_nonneg (sq_nonneg y) hk) hs
  unfold gain;rw [Yew.pull_eq]
  unfold Basin.speed at hh ⊢;dsimp
  linarith only [hh,hg,ht]
def levy (D:Point→ℝ) (p:Params) (u:Point) (d:ℝ):=
  (col D (Joint.pure p) u-(b₀ p+κ p*d)*col D bias u)/(κ p*col D shear u)
theorem match_iff (hk:0<κ p) (he:0<col D shear u):col D (pull p d e) u=0↔e=levy D p u d:=by
  unfold levy
  rw [eq_div_iff (mul_pos hk he).ne']
  simp only [Yew.pull,Basin.compete,col,map_sub,map_smul,smul_eq_mul]
  constructor <;>intro hv <;>linarith only [hv]
theorem levy_pos (hk:0<κ p) (hb:0<col D bias u) (he:0<col D shear u) (hh:0<price D p u 0):
    0<levy D p u 0:=by
  apply div_pos _ (mul_pos hk he)
  have hi:=(div_pos_iff_of_pos_right (mul_pos hk hb)).mp hh
  linarith only [hi]
theorem pivot_eq (p:Params) (e:ℝ):pull p 0 e=Joint.pivot p e:=by simp [Yew.pull,Basin.compete,Joint.pivot];abel
end Chambers.Skies.Median.Haven.Juniper