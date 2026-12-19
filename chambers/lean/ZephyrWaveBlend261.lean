import ZephyrWaveWindow261
import ZephyrDikeAdvance261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {q0 : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

open FourCycles (Params)
open Bautin (model)
open Skies.Median (Access)
variable {c : Params} {z : Plane} 
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
variable {v : Shelf.Site}
open FourCycles Confinement
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
open Duets (regular_cross)
open FourCycles.Restoration FourCycles.One.Stable
local notation "Δ" => Duets.D
open Fence.Port (Pair)
variable {x y : ℝ}

open Bautin.Sky (Tent res off g)
local notation "δ₀" => Bautin.Sky.dip
namespace Zephyr
variable {p:Params} {s w:ℝ}

namespace Tidepool
open Stream (P)
open Stream.Rill
open Arch.Arc.Loom (Scene)
open Slope (Peak)
open Slope.Ridge (pay)
variable {u d:Base} {t e T:ℝ} {i:Plane}
open Course (Lift Track)
variable {U:Flight p}
def blend (a b:Lift U) (r s:ℝ):Lift U where
  f y:=r*a.f y+s*b.f y
  g y:=r*a.g y+s*b.g y
  slope _ hy:=(((a.slope _ hy).const_mul r).fun_add ((b.slope _ hy).const_mul s)).congr_deriv (by ring)
  bounded:=by
    obtain ⟨A,hA⟩:=a.bounded
    obtain ⟨B,hB⟩:=b.bounded
    refine ⟨|r| * A + |s| * B,fun y hy=>?_⟩
    have aux (t u:ℝ) (ht:|(1+y)*t|≤A) (hu:|(1+y)*u|≤B):|(1+y)*(r*t+s*u)|≤|r| * A + |s| * B:=by
      rw [show (1+y)*(r*t+s*u)=r*((1+y)*t)+s*((1+y)*u) by ring]
      apply (abs_add_le ..).trans
      rw [abs_mul r,abs_mul s]
      exact add_le_add (mul_le_mul_of_nonneg_left ht (abs_nonneg _)) (mul_le_mul_of_nonneg_left hu (abs_nonneg _))
    exact ⟨aux _ _ (hA _ hy).1 (hB _ hy).1,aux _ _ (hA _ hy).2 (hB _ hy).2⟩
theorem blend_eq (a b:Lift U) (r s y:ℝ) (d e:Base):
    (blend a b r s).act (r • d+s • e) y=r*a.act d y+s*b.act e y:=by
  unfold Lift.act Course.signal blend Bautin.Sky.Pull.RV Bautin.Sky.Pull.QV
  dsimp;ring
def go (a:Scene p m) (x s:ℝ):=Dike.flow p s (pay a x s)
def phys (a:Scene p m) (x s:ℝ):=speedF p (go a x s)
theorem interpolate (a:Scene p m) (x s t:ℝ):
    phys a x (t*s)= -(1-t) • speedF p (Stream.Rill.wind p 0 (-pay a x 0)) + (-t) • speedF p (Stream.Rill.wind p s (-pay a x s)):=by
  unfold phys go Dike.flow speedF jd ed Stream.Rill.wind Slope.Ridge.pay
  ext <;> dsimp <;> ring
theorem cost_pos (w:Peak p):0<Slope.price p:=mul_pos w.scale_pos (div_pos w.cost_pos w.charge_pos)
theorem priced (a:Scene p m) (w:Peak p) (hx:Cross p m x) (hd:deriv (Δ p m) x=0)
    (hs:s∈Ioo 0 (Slope.price p)) (U:Flight p):
    ∃l:Lift U,∃r>0,∀y,0<y→ r*(1+y)≤l.act (phys a x s) y:=by
  have hh(t:ℝ):fderiv ℝ a.gap (pt p x) (crosswind p (Stream.Rill.wind p t (-pay a x t)),0)=0:=by
    rw [Slope.Ridge.pays a hx w.toSun hd,sub_self,zero_mul]
  have hH:Stream.Rill.H p<0:=by unfold Stream.Rill.H;rw [Stream.start w.toSun];exact mul_neg_of_neg_of_pos (neg_neg_of_pos w.inner) (add_pos zero_lt_one w.pos)
  obtain ⟨L,r,hr,h₁⟩:=Braid.incident U w.toSun w.short hH a hx hd le_rfl (Slope.Ridge.earn a hx w hd) (hh 0)
  obtain ⟨M,v,hv,h₂⟩:=Slope.incident U w a hx hd (hh (Slope.price p))
  let t:=s/Slope.price p
  have ht:0<t:=div_pos hs.1 (cost_pos w)
  have hk:0<1-t:=sub_pos.mpr ((div_lt_one (cost_pos w)).mpr hs.2)
  have he:t*Slope.price p=s:=div_mul_cancel₀ _ (cost_pos w).ne'
  refine ⟨blend L M (-(1-t)) (-t),(1-t)*r+t*v,by positivity,fun y hy=>?_⟩
  rw [←he,interpolate,blend_eq]
  linarith only [mul_le_mul_of_nonneg_left (h₁ y hy) hk.le,mul_le_mul_of_nonneg_left (h₂ y hy) ht.le]
end Tidepool

end Zephyr
end Chambers.Ascend.Dune
