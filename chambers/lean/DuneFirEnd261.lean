import DuneFirDrop261
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Ascend.Dune.Glade.Fir
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open Bautin (model)
open Bautin.Sky (Flight Roof Mismatch)
local notation "ChartZ" => Shelf.Site
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
local notation "Δ" => Duets.D
local notation "idx" => FourCycles.One.index
variable {p c:Params} {f:Coeff} {m z:Plane} {x y t L s a b:ℝ} {v:ChartZ}
open Arch (chart point port)
open Arch.Twig.Tie (Eligible)

theorem axis_zero (hq:0<x ∧ x<1):Sun (Arch.axis 0 x) ∧ (Arch.axis 0 x).θ=0:=by
  obtain ⟨hp,he⟩:=hq
  have hk:=sub_pos.mpr he
  have hg:1+4*(Arch.axis 0 x).k*(Arch.axis 0 x).C=1/(1+2*x)^2:=by
    simp only [Arch.axis,Params.k];field_simp;ring
  have hv:(Arch.axis 0 x).C<0:=by
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by positivity)
  refine ⟨⟨div_pos (by positivity) hk,hp,he,hv,hg.trans_gt (by positivity)⟩,?_⟩
  unfold Params.θ Params.k Arch.axis;dsimp;ring
theorem Big.tie (h:Big p):Eligible true (drop p (Q p)):=by
  have hu:frame p (Q p)=Arch.axis 0 (Q p):=by rw [frame,h.baseZ]
  obtain ⟨hw,ht⟩:=axis_zero (h.color ⟨le_rfl,h.bounds.2.2.le⟩)
  rw [←hu] at hw ht
  have hz:(drop p (Q p)).α=0 ∧ (drop p (Q p)).β=p.β:=Arch.zeros hw h.pos
  have he:Sun (drop p (Q p)):=Arch.sun hw h.pos
  have hd:budget (drop p (Q p)).A<(drop p (Q p)).β:=by rw [hz.2];exact h.paid
  have hg:=solvent he hz.1 ht.le h.tall le_rfl hd
  refine ⟨hg,hz.1,ht,?_,?_⟩
  · change p.A=(1-Q p)/Q p
    have hp:=h.pos
    unfold Q;field_simp;ring
  change 3*Q p-1<0
  linarith only [h.bounds.2.1]
theorem Big.finish (h:Big p) (hr:Reach f p):Aim f:=by
  let g:=fun u=>drop p (-u)
  have hs: -p.q< -Q p:=neg_lt_neg h.bounds.2.2
  have hi {x} (hx:x∈Ico (-p.q) (-Q p)):-x∈Ioc (Q p) p.q:=
    ⟨lt_neg.mpr hx.2,neg_le.mpr hx.1⟩
  have hc {x} (hx:x∈Icc (-p.q) (-Q p)):ContinuousAt (fun u=>codeP (g u)) x:=
    (h.cont ⟨le_neg.mpr hx.2,neg_le.mpr hx.1⟩).comp (f:=fun u:ℝ=> -u) continuousAt_id.neg
  have ht:Touch 2 true f (codeP (g (-Q p))):=by
    apply touch_left hs (hc ⟨hs.le,le_rfl⟩)
    intro u hu
    have hv {x} (hx:x∈Icc (-p.q) u):Big (g x):=h.ample_at (hi ⟨hx.1,hx.2.trans_lt hu.2⟩)
    have hw:Reach f (g u):=by
      apply travel (g:=g) (by unfold g;rwa [neg_neg,h.self]) hu.1
        (fun _ hx=>hc ⟨hx.1,hx.2.trans hu.2.le⟩) (fun _ hx=>(hv hx).toHigh)
      intro x hx _ _
      have he:=hv (Ioc_subset_Icc_self hx)
      exact Arch.rear he.toHigh.rest he.angle (quiet he)
    exact hw.1
  exact ⟨_,h.tie,by simpa only [g,neg_neg] using ht⟩
theorem High.aim (h:High p) (hr:Reach f p):Aim f:=by
  obtain ⟨q,hq,hw⟩:=h.stock hr
  exact hq.finish hw
end Chambers.Ascend.Dune.Glade.Fir

namespace Chambers.Ascend.Dune.Glade
open FourCycles (Params)
open Bautin (model)
theorem unified {p q:Params} {f g:Coeff} (h:Summit p) (k:Summit q) (hs:5<Focused.strength p)
    (ht:5<Focused.strength q) (hc:¬circuit (model p)) (hd:¬circuit (model q))
    (hu:Touch 2 true f (Shelf.code p)) (hv:Touch 2 true g (Shelf.code q)):Visit f g:=
  Arch.Twig.Tie.Home.same (Fir.High.aim ⟨h,hs⟩ ⟨hu,hc⟩) (Fir.High.aim ⟨k,ht⟩ ⟨hv,hd⟩)
end Chambers.Ascend.Dune.Glade