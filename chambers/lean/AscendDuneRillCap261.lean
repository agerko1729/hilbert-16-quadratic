import AscendDuneRillStep261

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

def width (c:Params):=c.α+c.β-c.θ*(1+c.A)
theorem form (c:Params) (hy:0<c.A) (s:ℝ): -Positive.correction c s=
    c.θ*(s-c.A)^2-width c*(s-c.A)+c.R c.A:=by
  have ha: c.α*(1+c.A)= -c.R c.A:=div_mul_cancel₀ _ (add_pos zero_lt_one hy).ne'
  unfold Positive.correction width
  linarith only [ha]
theorem cap (h:Sun c) (hy:0<c.θ) (hβ:0<c.β) (ha:c.α<0) (hm:m∈c.field.marks) (ht:0<m.2):
    4*c.θ*c.R c.A≤(width c)^2:=by
  obtain ⟨s,r,_,_,hr⟩:=ChamberInputs.corrected_above h.pos h.left h.k_pos (mul_neg_of_pos_of_neg hy ha)
    (mul_pos hy hβ) ((Saddle.regular_nest h.range ht).matched hm)
  have hs:=form c h.pos s
  rw [hr,sub_self,mul_zero,zero_mul,neg_zero] at hs
  have he:4*c.θ*c.R c.A=(width c)^2-(2*c.θ*(s-c.A)-width c)^2:=by linear_combination -4*c.θ*hs
  rw [he];exact sub_le_self _ (sq_nonneg _)
theorem bounded (h:Backing 2 false c m z) (ht:0<c.θ):∃T,0<T∧¬Rig 2 false (cool c T):=by
  let T:=(width c)^2/(4*c.θ)+1
  refine ⟨T,by unfold T;positivity,?_⟩
  rintro ⟨a,b,k⟩
  have he:=cap k.toSun ht k.good.away (k.toGlass.alpha.1 k.signed) (k.toGlass.mark (by decide)) k.up
  have hu:width (cool c T)=width c:=by unfold width;rw [sum_up];rfl
  rw [hu,force_up] at he
  change 4*c.θ*(c.R c.A+T)≤_ at he
  have hv:0<c.R c.A:=by simpa only [cool_start] using (ascent h ht (t:=0) le_rfl).2
  have he':4*c.θ*T=(width c)^2+4*c.θ:=by unfold T;field_simp
  linarith only [he,he',mul_pos ht hv,ht]

structure Pin (f:Coeff) (p:Params) (m:Plane) (x:ℝ):Prop extends Sound p where
  angle:0<p.θ
  hot:0<p.field.trace m
  edge:Cross p m x
  flat:deriv (Δ p m) x=0
  touch:Touch 2 false f (codeP p)

theorem rise (h:Backing 2 false c m z) (hc:0<c.θ) (hf:Visit f (model c)):
    ∃t a x,0<t∧Pin f (cool c t) a x:=by
  obtain ⟨T,hT,he⟩:=bounded h hc
  let g:=fun t=>codeP (cool c t)
  have hp:Continuous g:=by dsimp [g,Shelf.code,cool,Ascend.height,base,Ascend.ceiling,Params.t];fun_prop
  have hh:Stays 2 false f (param (g 0)):=by
    simp only [g,cool_start,Shelf.recover]
    exact ⟨⟨_,_,h⟩,hf⟩
  by_contra! hn
  have hu:∀r∈Ioc 0 T,Touch 2 false f (g r)→Rig 2 false (param (g r)):=by
    intro r hr hu
    obtain ⟨a,h₁⟩:=ascent h hc hr.1.le
    obtain ⟨m,hm,hy⟩:=a.toSun.forward
    have h₂:0<(cool c r).field.trace m:=a.good.heat (b:=false) hy hm h₁
    have h₃:Hard (cool c r) m:=by
      intro x hx hN;exact hn r m x hr.1 ⟨a,hc,h₂,hx,hN,hu⟩
    have hv:=a.good.regular hy hm h₂.ne' a.safe h₃ a.top.lower
    exact Good.known (by simpa [g] using a.good) hy (by simpa [g] using hm) hu.rig (by simpa [g] using hv) (by simpa [g,side] using h₂)
  have hh:Rig 2 false (cool c T):=by
    simpa [g] using (follow hh (fun _ _=>hp.continuousAt) hu T ⟨hT.le,le_rfl⟩).1
  exact he hh
end Stream.Rill
end Chambers.Ascend.Dune
