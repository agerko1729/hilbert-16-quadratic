import AscendDuneRemote261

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
variable {c : Params} {z : Plane} {b : Bool}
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
open Duets (Limits Free Stem)
variable {R : ℝ}

namespace Load
open Joint
open Motion (col)
variable {d : Base}
variable {g:ℝ→Base} {t:ℝ}
theorem Thread.along (h:Thread c m) (hx:Cross c m x) (he:g t=base c) (hd:HasDerivAt g d t):
    HasDerivAt (fun u=>h.val (x,g u)) (col h.val (0,d) (x,base c)) t:=by
  exact (h.reg hx.ray hx.zero).1.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq t
    ((hasDerivAt_const t x).prodMk hd) (by rw [he])
theorem Thread.negative (h:Thread c m) (hx:Cross c m x) (he:g t=base c) (hd:HasDerivAt g d t)
    (hu:0<col h.val (0,d) (x,base c)): ∀ᶠu in 𝓝[<] t,h.val (x,g u)<0:=by
  have hv:=h.along hx he hd
  have h₀:h.val (x,g t)=0:=by rw [he,h.here];exact sub_eq_zero.mpr hx.fix
  have hp:=eventually_nhdsWithin_sign_eq_of_deriv_pos (hv.deriv.trans_gt hu) h₀
  filter_upwards [hp.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with u hr hu
  exact sign_eq_neg_one_iff.mp (hr.trans (sign_neg (sub_neg.mpr hu)))
theorem Thread.focus (h:Thread c m) (hy:0<m.2) (ht:0<c.field.trace m) :
    ∀ᶠu in 𝓝 (base c),0<(h.mark u).2 ∧ 0<(fit c u).field.trace (h.mark u):=by
  have hr:=h.smooth.continuousAt
  have hp:ContinuousAt (fun u:Base=>(fit c u).field.trace (h.mark u)) (base c):=by
    simp only [fit,Params.field,Field.trace,Poly.dx,Poly.dy];fun_prop
  rw [←h.point] at hy ht
  exact (hr.snd.eventually_mem (Ioi_mem_nhds hy)).and (hp.eventually_mem (Ioi_mem_nhds ht))
theorem prior (hp:Sun c) (hx:Cross c m x) (ht:0<c.field.trace m)
    (hh:deriv (Δ c m) x=0) (he:g t=base c) (hd:HasDerivAt g d t) (a:Driver c (0,d)):
    ∀ᶠu in 𝓝[<] t, ∃m∈(fit c (g u)).field.marks,0<m.2:=by
  have h₁:=enclosed_good hx.surrounds hx.zero
  obtain ⟨h⟩:=thread hp hx.pos hx.zero (good_det h₁)
  obtain ⟨R,hR,hS⟩:=Duets.longer hx
  obtain ⟨L,hL,hl⟩:=((show ∀ᶠr in 𝓝[>] (0:ℝ),r∈Ioo 0 x from Ioo_mem_nhdsGT hx.ray.pos).and
    ((source_sign h₁ ht).filter_mono nhdsWithin_le_nhds)).exists
  have hX:Duets.Span c m L x:=fun _ hr=>hS _ ⟨hL.1.trans_le hr.1,hr.2.trans hR.le⟩
  have hr:=hX L ⟨le_rfl,hL.2.le⟩
  have hu:ContinuousAt (fun u:Base=>h.val (L,u)) (base c):=
    (h.reg hr hx.zero).1.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
  have hv:Tendsto g (𝓝[<] t) (𝓝 (base c)):=he ▸ hd.continuousAt.mono_left nhdsWithin_le_nhds
  filter_upwards [h.negative hx he hd (h.push hp hx hh a),hv.eventually h.solved,
    hv.eventually (h.band hX hx.zero),hv.eventually (h.focus hx.pos ht),
    hv.eventually (hu.eventually_mem (Ioi_mem_nhds ((h.here L).trans_gt (hl hr))))] with u hu he hv hs hl
  obtain ⟨r,hr,hd⟩:=intermediate_value_Icc' hL.2.le (Duets.span_cont he hv) ⟨hu.le,hl.le⟩
  have H:Cross (fit c (g u)) (h.mark (g u)) r:=⟨he,hs.1,hv _ hr,sub_eq_zero.mp hd⟩
  exact ⟨_,⟨_,strong_orbit H.periodic H.zero (horiz _) hs.2.ne' H.surrounds⟩,hs.1⟩
end Load
end Chambers.Ascend.Dune
