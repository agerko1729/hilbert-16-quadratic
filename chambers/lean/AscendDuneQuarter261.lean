import AscendDuneHalf261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {p : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

namespace Equal
open FourCycles (Params)
open Bautin.Sky (Mismatch Flight)
open Bautin (model)
local notation "WW" => FourCycles.Saddle.W
local notation "FF" => FourCycles.Saddle.F
local notation "JJ" => FourCycles.Saddle.J
local notation "SS" => FourCycles.Saddle.S
local notation "PP" => FourCycles.Saddle.pole
variable {c : Params} {l r : ℝ}

theorem both {x y : ℝ} (hx : 0<x) (hy : 0<y) (hn : y-x≠0)
    (he : x^3/(1+x^4)=y^3/(1+y^4))
    (hf : x^3*(-1/(3/4)+(1-3)/(1/4*x^4)-3/((1+1/4)*(x^4)^2))=
      y^3*(-1/(3/4)+(1-3)/(1/4*y^4)-3/((1+1/4)*(y^4)^2))) : False := by
  let t:=x*y
  let a:=x^2+x*y+y^2
  have ht : 0<t := mul_pos hx hy
  have h₀ : (y-x)*(a-t^3)=0 := by field_simp at he;unfold t a;linarith only [he]
  have ha := sub_eq_zero.mp ((mul_eq_zero.mp h₀).resolve_left hn)
  have h₁ : (y-x)*(5*t^5*a-30*t^4-9*(a^2-t*a-t^2))=0 := by
    field_simp at hf
    unfold t a
    linarith only [hf]
  have hg := (mul_eq_zero.mp h₁).resolve_left hn
  have hv : 0<t^2-3 := by
    apply pos_of_mul_pos_right _ ht.le
    rw [show t*(t^2-3)=t^3-3*t by ring,←ha,show a-3*t=(y-x)^2 by unfold t a;ring]
    exact sq_pos_of_ne_zero hn
  rw [ha] at hg
  have he : 0<5*t^4+6*t^2-3 := by linarith only [hv,pow_pos ht 4]
  linarith only [hg,mul_pos (mul_pos (sq_pos_of_pos ht) hv) he]

theorem quarter (h : Level c) (hq : c.q=1/4) (ha : c.A=3) : Mismatch c := by
  apply h.upper_miss
  intro l r hl hv hf he
  let root (a : ℝ) := a^(1/4:ℝ)
  have hk : c.k=3/4 := by rw [Params.k,hq];norm_num
  have hd {a : ℝ} (hz : 0<a) : (root a)^4=a := by
    unfold root
    rw [←Real.rpow_mul_natCast hz.le];norm_num
  have hs {a : ℝ} (hz : 0<a) : SS c a=(root a)^3 := by
    unfold root
    rw [FourCycles.Saddle.S,hk,←Real.rpow_mul_natCast hz.le];norm_num
  let x:=root l
  let y:=root r
  have hr := hl.trans hv
  have hu : x^4=l := hd hl
  have ht : y^4=r := hd hr
  have hn : y-x≠0 := by intro e;rw [sub_eq_zero.mp e,hu] at ht;exact hv.ne ht
  simp only [FourCycles.Saddle.F,FourCycles.Saddle.J,FourCycles.Saddle.K,hk,hq,ha,hs hl,hs hr] at hf he
  change x^3/(1+l)=y^3/(1+r) at he
  change x^3*(-1/(3/4)+(1-3)/(1/4*l)-3/((1+1/4)*l^2))=
    y^3*(-1/(3/4)+(1-3)/(1/4*r)-3/((1+1/4)*r^2)) at hf
  rw [←hu,←ht] at hf he
  exact both (Real.rpow_pos_of_pos hl _) (Real.rpow_pos_of_pos hr _) hn he hf

end Equal
end Chambers.Ascend.Dune
