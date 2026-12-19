import ZephyrWaveFloor261
import ZephyrWaveShelter261
import ZephyrWaveNear261
import ZephyrCoveEnd261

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
open Slope.Ridge (priceD)
theorem solid_heat (h:Solid p T e) (hp:Sun p) (ht:0≤t):Solid (cool p t) T e:=by
  have hu:Sun (cool p t):=⟨hp.pos,hp.left,hp.right,hp.down,hp.gap⟩
  intro y hy
  have hk:=h y hy
  rcases hy.2.eq_or_lt with rfl|hy
  · exact floor_zero hu
  rw [wall_value hp hy.ne] at hk
  rw [wall_value hu hy.ne,force_up,show (cool p t).A=p.A from rfl]
  linarith only [hk,mul_nonneg ht (sq_nonneg y)]
theorem cool_shift (p:Params) (s t:ℝ):cool (cool p s) t=cool p (s+t):=by simp [cool,add_assoc]
theorem cook (p:Params) (ht:0<t):Heat p (cool p t):=by
  refine ⟨rfl,rfl,fun {y} hy=>?_⟩
  dsimp [cool];linarith only [ht]
def beneath (f:Coeff) (p:Params):=∀ᶠt in 𝓝[<] (0:ℝ),Stays 1 true f (cool p t)
theorem attached (h:beneath f p):Touch 1 true f (codeP p):=by
  intro hn
  obtain ⟨u,hu,hv⟩:=(h.and (((cool_reg p).eventually hn).filter_mono nhdsWithin_le_nhds)).exists
  exact hv (by simpa using hu)
def up:Base:=(0,0,1)
theorem cool_path (h:Sun p) (t:ℝ):codeP (cool p t)=codeP p+t • crosswind p up:=by
  rw [←vertical h,record,←frame_read h]
  ext <;> simp [Stream.Rill.frame,Stream.Rill.read,crosswind,up]
theorem reg (h:Sun p):Continuous (fun t=>codeP (cool p t)):=by
  simp only [cool_path h];fun_prop
theorem drive (hp:Sun p) (a:Scene p m) (hx:Cross p m x) (he:deriv (Δ p m) x=0):
    0<fderiv ℝ a.gap (pt p x) (crosswind p up,0):=by
  rw [impulse _ hp hx,show (0,speedF p up)=bias by
    simp [speedF,ed,jd,up,bias]]
  exact priceD a hx hp he
theorem earlier (hp:Sun p) (a:Scene p m) (hx:Cross p m x) (he:deriv (Δ p m) x=0):
    ∀ᶠt in 𝓝[<] (0:ℝ),Δ (cool p t) (a.mark (codeP (cool p t))) x<0:=by
  let g:=fun t=>(codeP (cool p t),x)
  have hd:HasDerivAt g (crosswind p up,0) 0:=by
    unfold g
    simp only [cool_path hp]
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const (crosswind p up)).const_add (codeP p)).prodMk (hasDerivAt_const 0 x)
  have heq:pt p x=g 0:=by simp [pt,g]
  have hG:=((a.reg hp hx.ray hx.zero).1.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd heq).deriv
  have hz:(a.gap ∘ g) 0=0:=by rw [Function.comp_apply,←heq,pt,a.here];exact sub_eq_zero.mpr hx.fix
  have hh:=eventually_nhdsWithin_sign_eq_of_deriv_pos (hG.trans_gt (drive hp a hx he)) hz
  filter_upwards [hh.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hs
  have hu:=sign_eq_neg_one_iff.mp (ht.trans (sign_neg (sub_neg.mpr hs)))
  simpa only [g,Function.comp_apply,Arch.Arc.Loom.Scene.gap,Shelf.recover] using hu
end Tidepool

end Zephyr
end Chambers.Ascend.Dune
