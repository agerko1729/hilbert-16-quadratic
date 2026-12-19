import AscendDuneWoolBud261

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
namespace Arch
open Bautin.Sky (g off dip railA railB bendK res)
open Bautin.Sky.Pull (Rm Ry RV QV Qy Q_D R_D)
open Bautin.Sky.Press (V factor G K H Hm Hy shape tilt)
open FourCycles.Variation (κ b₀ lam)
open Dune.Stream (lo hi)
variable {p:Params} {s t:ℝ}

open FourCycles (Params)
open Channel (Drag Hitch)
open Bautin.Sky (Mismatch)
variable {v:Shelf.Site}

open FourCycles.One (largeRadius index)
variable {a b:ℝ}

open Dune.Course (Lift Track pace power coeff transport)
variable {g:ℝ→Params} {speed:ℝ→ℝ} {d:ℝ→Base}

open Shelf (room)
local notation "idx"=>FourCycles.One.index
variable {k T : ℝ}

namespace Wool

variable {B v:ℝ→ℝ}
def thread (p:Params) (B:ℝ→ℝ) (t:ℝ):=point p t (B t)
def shapeD (p:Params) (t:ℝ):=(1+t)/room p t
def moveD (p:Params) (B v:ℝ→ℝ) (t:ℝ):=boost (thread p B t) (v t)
def flowD (p:Params) (B v:ℝ→ℝ) (t:ℝ):=HasDerivAt B (shapeD p t*(p.k*(p.θ-B t)/t+v t)) t
theorem move (h:Sun p) (hx:x∈Ioo 0 (port p)) (hh:flowD p B v x):
    Local (thread p B) (shapeD p) (moveD p B v) x:=by
  have hv:0<room p x:=by rw [room_id h];exact mul_pos h.k_pos (sub_pos.mpr hx.2)
  have hw:=add_pos zero_lt_one hx.1
  have hs:ContDiffAt ℝ 1 (shapeD p) x:=by
    have he:ContDiffAt ℝ 1 (room p) x:=by unfold room;fun_prop
    unfold shapeD;fun_prop (disch:=positivity)
  have hd:HasDerivAt id (shapeD p x*(room p x/(1+x))) x:=by
    apply (hasDerivAt_id x).congr_deriv
    unfold shapeD;field_simp
  exact boosted (A:=id) (v:=v) h hx.1 (div_pos hw hv) hv.ne' contDiffAt_id hs hd hh
theorem moving (h:Sun p) (hx:0<x) (hh:ContinuousAt B x):Along (thread p B) x:=by
  let g:=thread p B
  refine ⟨?_,by simp [thread,chart],?_⟩
  · simp only [thread,recorded,chart];fun_prop
  have he:(fun u=>Ascend.score (g u))=ᶠ[𝓝 x] fun u=>(p.q*u-p.k)*B u+p.k*(1+u)^2*p.θ:=by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    unfold Ascend.score g thread;rw [(zeros h hy).2];rfl
  exact (show ContinuousAt (fun u=>(p.q*u-p.k)*B u+p.k*(1+u)^2*p.θ) x by fun_prop).congr_of_eventuallyEq he

def rev (g:ℝ→Params) (x:ℝ):=g (-x)
theorem Along.rev (h:Along g (-x)):Along (Wool.rev g) x:=
  ⟨h.1.comp (f:=fun x:ℝ=> -x) continuousAt_id.neg,h.2.1,h.2.2.comp (f:=fun x:ℝ=> -x) continuousAt_id.neg⟩
theorem reverse_track {d':Base} (h:Track g d' a (-x)):Track (rev g) (-d') a x:=by
  have hd:= (hasDerivAt_id' x).fun_neg
  refine ⟨fun r=>h.q _,fun r=>h.C _,neg_ne_zero.mpr h.ne,h.pos,?_,?_,?_⟩
  · exact (h.A.comp x hd).congr_deriv (by simp)
  · exact (h.e.comp x hd).congr_deriv (by simp)
  exact (h.j.comp x hd).congr_deriv (by simp)
theorem toward (h:Sun p) (hθ:p.θ<0) (hq:1/3<p.q) (ht:t<largeRadius p) (hst:s≤t)
    (hb:Bud f (thread p B t)) (hm:∀x∈Icc s t,Good (thread p B x)∧flowD p B v x∧
      0≤v x ∧ (Ascend.score (thread p B x)<0→v x≤ -squeeze (thread p B x)) ∧
      (v x=0 ∨ Quiet (thread p B x))):Bud f (thread p B s):=by
  let g:=thread p B
  have ha:Bud f (rev g (-t)):=by simpa [rev]
  have hw (x:ℝ) (hx:x∈Icc (-t) (-s)):(-x)∈Icc s t:=⟨by linarith only [hx.2],by linarith only [hx.1]⟩
  have hF:Bud f (rev g (-s)):=by
    apply ha.down (neg_le_neg hst)
    · intro x hx
      obtain ⟨hS,hD,_⟩:=hm _ (hw _ hx)
      apply Along.rev
      exact moving h hS.pos hD.continuousAt
    intro x hx
    have hy:=hw _ (Ioc_subset_Icc_self hx)
    have hs:=hy.2.trans_lt ht
    obtain ⟨hS,hD,hP,hV,hQ⟩:=hm _ hy
    have hk:=move h ⟨hS.pos,hs.trans (hierarchy h hq).2⟩ hD
    exact ⟨⟨hS,hθ,(zeros h hS.pos).1,hq,hs⟩,_,_,hP,hV,hQ,reverse_track hk.track⟩
  simpa [rev,g] using hF

theorem return_bud (h:Bud f p) (he:Side p) (ht:s≤p.A)
    (hm:∀x∈Icc s p.A,Good (thread p (width p) x)):Bud f (thread p (width p) s):=by
  have hs:=h.1.1.toSun
  have hr {x:ℝ}(hx:x≤p.A):room p x≠0:=by
    rw [room_id hs]
    exact (mul_pos hs.k_pos (sub_pos.mpr (hx.trans_lt (he.2.trans (hierarchy hs he.1).2)))).ne'
  have h₀:Bud f (thread p (width p) p.A):=by simpa [thread,initial (hr le_rfl),self h.1.1.toWeak.rest]
  apply toward (v:=fun _=>0) hs h.1.1.angle he.1 he.2 ht h₀
  intro x hx
  have hu:=hm x hx
  have hw:0<x:=hu.pos
  have hy:=rateD hs hw (hr hx.2)
  refine ⟨hu,by simpa [flowD,shapeD] using hy,le_rfl,fun hS=>?_,.inl rfl⟩
  exact neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg hS.le (mul_pos hw (add_pos zero_lt_one hw)).le)
end Wool
end Arch

end Chambers.Ascend.Dune
