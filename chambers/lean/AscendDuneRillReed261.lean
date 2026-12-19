import AscendDuneRillSlim261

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

namespace Stream.Rill
open FourCycles Confinement Restoration One.Stable
open Arch.Arc.Loom
variable {p:Params} {s t:ℝ} {v:Shelf.Site}

def depth (p:Params) (s:ℝ):=p.k*(1+s)^2*p.θ/(p.k-p.q*s)
def site (p:Params) (s:ℝ):=Arch.chart p s (depth p s)
def point (p:Params) (s:ℝ):=param (site p s)
def center (p:Params):=p.k/(1+p.q)
def span (p:Params):Set ℝ:=uIcc p.A (center p)
structure Reed (p:Params) (s:ℝ):Prop where
  pos:0<s
  front:0<p.k-p.q*s
  size:(1+2*p.q)*(1+s)<5
theorem Seed.self (h:Seed p):Reed p p.A:=⟨h.pos,h.front,h.size⟩
theorem between (h:Sun p):Reed p (center p):=by
  have hq:=h.left
  have hk:=h.k_pos
  have he:(1+p.q)*center p=p.k:=mul_div_cancel₀ _ (by positivity)
  have ha:0<center p:=div_pos hk (by positivity)
  refine ⟨ha,by linarith only [he,ha],?_⟩
  unfold Params.k at he
  linarith only [he,ha]
theorem Seed.inside (h:Seed p) (hr:s∈span p):Reed p s:=by
  rw [span,uIcc_eq_union] at hr
  have hw (a b:ℝ) (ha:Reed p a) (hb:Reed p b) (hr:s∈Icc a b):Reed p s:=by
    refine ⟨ha.pos.trans_le hr.1,?_,?_⟩
    · exact hb.front.trans_le (sub_le_sub_left (mul_le_mul_of_nonneg_left hr.2 h.left.le) _)
    exact (mul_le_mul_of_nonneg_left (add_le_add_right hr.2 1) h.toSun.bank.le).trans_lt hb.size
  exact hr.elim (hw _ _ h.self (between h.toSun)) (hw _ _ (between h.toSun) h.self)
theorem Seed.depth_eq (h:Seed p):depth p p.A=p.β:=by
  apply (div_eq_iff h.front.ne').mpr
  exact h.value.symm.trans (mul_comm ..)
theorem Seed.starts (h:Seed p) (hg:Good p):site p p.A=codeP p:=by
  rw [site,h.depth_eq,Arch.origin (hg.rest h.pole)]
theorem steady (u:Reed p s):ContinuousAt (site p) s:=by
  have ht:=u.front.ne'
  unfold site depth Arch.chart
  fun_prop
theorem seed (h:Sun p) (ht:0<p.θ) (u:Reed p s):Seed (point p s):=by
  let a:=point p s
  have hk:=h.k_pos
  have hu:=u.pos
  have hw:=u.front
  have hz:a.α=0∧a.β=depth p s:=Arch.zeros h hu
  have hh:0<depth p s:=by unfold depth;positivity
  refine ⟨Arch.sun h hu,ht,hz.1,hz.2.trans_gt hh,?_,u.size⟩
  change (p.q*s-p.k)*a.β+p.k*(1+s)^2*p.θ=0
  rw [hz.2]
  have he:(p.k-p.q*s)*depth p s=p.k*(1+s)^2*p.θ:=mul_div_cancel₀ _ hw.ne'
  linarith only [he]
theorem Seed.mid (h:Seed p) (hl:0≤lo p) (hu:0≤hi p):Good p:=
  h.slim.bay (h.course.entry hl) (h.course.exit hu)
theorem trunk (h:Sun p) (ht:0<p.θ):Arch.Twig.Field (point p (center p)) false:=by
  have k:=seed h ht (between h)
  have hq:=h.left
  have hk:0<p.k:=h.k_pos
  apply k.valid
  apply k.mid
  · change 0≤(1+p.q)*center p-p.k
    rw [center,mul_div_cancel₀ _ (by positivity),sub_self]
  apply Stream.tight k.toSun
  change center p≤1
  exact (div_le_one (add_pos zero_lt_one hq)).mpr (by unfold Params.k;linarith)

end Stream.Rill
end Chambers.Ascend.Dune
