import ZephyrWaveFloor261
import ZephyrWaveWall261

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
structure Buffer (p:Params) (T e:ℝ):Prop where
  pos:0<T
  step:0<e
  one:T*e≤p.θ
  half:(1+T)*(T*e)≤1/2
theorem setup (w:Good p) (ht:0<T) (ha:0<p.θ):∃e,Buffer p T e ∧ Solid p T e:=by
  have hh:∀ᶠe in 𝓝 (0:ℝ),T*e<p.θ∧(1+T)*(T*e)<1/2:=by
    have h₁:Continuous (fun e:ℝ=>T*e):=by fun_prop
    have h₂:Continuous (fun e:ℝ=>(1+T)*(T*e)):=by fun_prop
    exact (h₁.continuousAt.eventually_lt_const (by simpa using ha)).and
      (h₂.continuousAt.eventually_lt_const (by norm_num))
  obtain ⟨e,hp,hb,hc⟩:=((show ∀ᶠe in 𝓝[>] (0:ℝ),0<e from self_mem_nhdsWithin).and
      ((hh.and (start (T:=T) w)).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨e,⟨ht,hp,hb.1.le,hb.2.le⟩,hc⟩
theorem Buffer.move (b:Buffer p T e) (h:c.θ=p.θ):Buffer c T e:=⟨b.pos,b.step,b.one.trans_eq h.symm,b.half⟩
def Raises (p:Params) (T e:ℝ) (d:Base):=∀y∈Icc (-1:ℝ) 0,wall p T e y=0→0<responseG p (amount T e p.A,0) d y
theorem raises (a:Scene p m) (k:Peak p) (w:Shore p) (hx:Cross p m x) (he:deriv (Δ p m) x=0)
    (b:Buffer p T e) (h:Soft p T e) (hp:p.A<T):Raises p T e (-Stream.Rill.wind p 0 (-pay a x 0)):=by
  let E:=amount T e p.A
  have hu:0<E:=amount_pos b.step hp
  have hv:E≤T*e:=mul_le_mul_of_nonneg_right (max_le (sub_le_self _ w.pos.le) b.pos.le) b.step.le
  intro y hy hz
  have hs:y<0:=hy.2.lt_of_ne (fun he=>by rw [he] at hz;exact (floor_zero w.toSun).ne' hz)
  have hR:p.R y=(p.A-y)*E:=by rw [wall_value w.toSun hs.ne,mul_eq_zero] at hz;exact sub_eq_zero.mp (hz.resolve_right (pow_ne_zero _ hs.ne))
  have h₁:-1<y:=hy.1.lt_of_ne (fun he=>by
    rw [←he] at hR
    have hh:E<p.β:=(hv.trans b.one).trans_lt w.back
    rw [Params.β,lt_div_iff₀ (add_pos zero_lt_one w.pos)] at hh
    linarith only [hR,hh])
  have h₂: p.R y≤1/2:=by
    rw [hR]
    exact (mul_le_mul (show p.A-y≤1+T by linarith only [hp,h₁]) hv hu.le (by linarith only [b.pos])).trans b.half
  have hB:Slope.Ridge.Bar p (-y):=⟨k,w.short,w.two,w.coefficient,neg_pos.mpr hs,by linarith only [h₁],by simpa using h₂⟩
  have ht:Stream.Rill.H p*Stream.Rill.tip p y<pay a x 0:=by simpa only [neg_neg] using (Slope.Ridge.test hB).trans_lt (Slope.Ridge.profit a hx hB he)
  let v:=Stream.Rill.wind p 0 (-pay a x 0)
  have heq:=reaction w.toSun h ⟨h₁,hs⟩ hs.ne hz 0 (-pay a x 0)
  have hk:=w.k_pos
  have ha:=add_pos zero_lt_one w.pos
  have h₃: (-p.k*(1+p.A)+y)/(1+p.A)*E<0:=
    mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (add_neg (mul_neg_of_neg_of_pos (neg_neg_of_pos hk) ha) hs) ha) hu
  have hh:responseG p (E,0) v y<0:=by
    simp only [Stream.Rill.weight,neg_zero,zero_mul,Real.exp_zero,mul_one,mul_zero,zero_sub,sub_zero] at heq
    unfold v E at *
    rw [heq,←neg_mul]
    linarith only [ht,h₃]
  rw [show responseG p (E,0) (-v) y= -responseG p (E,0) v y by unfold responseG;dsimp;ring]
  exact neg_pos.mpr hh
end Tidepool

end Zephyr
end Chambers.Ascend.Dune
