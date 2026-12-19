import AscendDuneRillTight261
import AscendBasinOpp261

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

namespace Braid
open FourCycles Confinement Restoration One.Stable
open Arch.Arc.Loom
open Basin (Area)
variable {p:Params} {s t:ℝ} {v:Shelf.Site}

theorem region (h:Sun p) (ht:0<p.θ) (hb:0≤p.β)
    (hx:Cross p m x) (hw:p.field.trace m<0) (hd:deriv (Δ p m) x≤0):Area p:=by
  have hm:m∈p.field.marks:=⟨_,strong_orbit hx.periodic hx.zero (horiz p) hw.ne hx.surrounds⟩
  have hh:=(disk_marks _).subset_good hm
  have ha:0<p.α:=by
    rcases Params.sign_of_upper_mark h.range hx.pos hm with hs|hs|hs
    · exact hs.2
    · exact (hw.ne hs.1).elim
    exact (hw.not_gt hs.1).elim
  obtain ⟨G,hG,hP⟩:=hx.ray.orbit hx.zero hx.fix
  have hv:launch m x∈G∩markRay m:=hG.symm ▸ mem_singleton _
  have hz:=periodic_inside hP.periodic hh (horiz p) hv.1
  rw [delta_eq hx.ray hx.zero,sub_nonpos] at hd
  obtain ⟨h₁,h₂⟩:=ChamberInputs.smaller_residues (h.small ht) ha hb ⟨hh,hw⟩ hx.pos hz hP hd
  exact Basin.deep (ChamberInputs.smaller_sink (h.small ht) ha hb ⟨hh,hw⟩ hx.pos hz hP hd) h₁ (fun _=>h₂.le)
theorem coefficient (h:Area p):p.e<0:=by
  have ha:=h.pos
  have ht:=h.t_pos
  have hk:=h.k_pos
  have hq:0<1+p.q:=by linarith only [h.low]
  have hw:0<p.k-p.q:=by unfold Params.k;linarith only [h.high]
  have hc:0<p.C+(1+p.q)*p.t^2:=by
    have he:(p.C+(1+p.q)*p.t^2)*p.k=p.θ*p.k+(p.k-p.q)*(1+p.q)*p.t^2:=by
      have :=h.bank;unfold Params.θ Params.t;field_simp;ring
    exact pos_of_mul_pos_left (he.trans_gt (add_pos (mul_pos h.theta hk) (by positivity))) hk.le
  rw [p.interpolate_e h.pos h.bank.ne']
  linarith only [mul_neg_of_pos_of_neg hc (show 1-p.A<0 by linarith only [h.large]),h.alpha,h.back,h.theta]
theorem slope_neg (w:Sun p) (h:Area p) (hy:0<y):slope p y<0:=by
  have hu:=h.c_pos
  have hd:=w.left
  have ht:=h.t_pos
  have ha:=h.pos
  have hv:0<c₂ p:=by unfold c₂;positivity
  unfold Confinement.slope
  linarith only [coefficient h,mul_neg_of_neg_of_pos w.down hy,show 0<c₁ p/y^2 by positivity,
    show 0<2*c₂ p/y^3 by positivity]
theorem positive (w:Sun p) (h:Area p) (hy:0<m.2) (he:p.field.eval m=0):0<p.field.det m:=by
  rw [(station w he).2.2.2.1]
  exact mul_pos_of_neg_of_neg (neg_neg_of_pos hy) (slope_neg w h hy)
theorem bay (w:Sun p) (h:Area p) (hy:0<m.2) (he:p.field.eval m=0):Bay p m:=
  ⟨w,hy,he,positive w h hy he,fun _ hu hv=>h.same hv he hu hy (positive w h hu hv).le (positive w h hy he).le⟩
theorem good (w:Sun p) (h:Area p) (hg:Stream.Exit p):Good p:=by
  refine ⟨w,?_,h.theta.trans h.back,w.rear⟩
  intro m he
  rw [←determinant]
  obtain ⟨hn,_,hu,hv,_⟩:=station w ((evalu ..).trans he)
  rcases hn.lt_or_gt with hy|hy
  · have hh:m.2< -1:=lt_of_not_ge fun k=>(hg _ k hy).ne' hu
    rw [hv];apply mul_pos (neg_pos.mpr hy)
    simpa using h.left_zero w.down (v:= -m.2) (by linarith only [hh]) (by simpa using hu)
  exact positive w h hy ((evalu ..).trans he)
theorem back (w:Sun c) (h:Area c) : Bautin.Sky.Mismatch c.flipped := by
  apply Basin.Vale.mismatch w.flip.pos w.left w.right
  intro y hy
  obtain ⟨ha,hb⟩:=c.flipped_residues h.pos
  unfold Positive.correction
  rw [ha,hb]
  change -c.θ*(y-1/c.A)*(1+y)+(-c.α/c.A)*(y-1/c.A)+(-c.β/c.A)*(1+y)<0
  have ht:=h.theta
  have hv:=h.pos
  apply neg_of_mul_neg_right (a:=c.A^2) _ (sq_nonneg _)
  have he:c.A^2*(-c.θ*(y-1/c.A)*(1+y)+(-c.α/c.A)*(y-1/c.A)+(-c.β/c.A)*(1+y))=
    -c.A^2*c.θ*y*(1+y)-c.A*(c.α+c.β-c.θ)*(1+y)+c.α*(1+c.A):=by field_simp;ring
  rw [he]

  have hh:0<c.α+c.β-c.θ:=by linarith only [h.alpha,h.back]
  linarith only [show 0<c.A^2*c.θ*y*(1+y) by positivity,show 0<c.A*(c.α+c.β-c.θ)*y by positivity,h.top w.down]

end Braid
end Chambers.Ascend.Dune
