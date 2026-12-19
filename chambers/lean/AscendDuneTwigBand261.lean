import AscendDuneTwigClean261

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

namespace Twig
open FourCycles.Confinement (Signed HasRay)
open RootsChart (cut Smooth)
open Knit (frame origin stem key put frame_origin frame_reg put_stem Vars M W D Row Key W_coeff W_smooth M_smooth yard)
local notation "DN" => Knit.D
local notation "origin" => Knit.origin
variable {L R:ℝ}

open FourCycles.Confinement.Hopf (Bands band_birth inner_sign near_good)
open FourCycles.Confinement (LyapOrder)
variable {b:Bool}

theorem Field.near (h:Field p b) (a:Design p) (hL:0<L):
    ∃s∈Ioo 0 L,∀ᶠv in 𝓝 (codeP p),Rig 2 b (param v)↔side b v.2.2.2∧Dips b (param v) (a.mark v) s:=by
  let f:=model p
  let m:=vertex p
  let c:=fun v=>(model (param v),a.mark v)
  have hw:Tendsto c (𝓝 (codeP p)) (𝓝 (f,m)):=by
    simpa [a.point] using ((Shelf.works (v:=codeP p) h.left).prodMk a.reg.continuousAt).tendsto
  obtain ⟨P,hp⟩:=h.order
  obtain ⟨R,hR,he⟩:=h.clean.forward (m:=2) (s:=sign b) P
  have ht:=h.zeroTrace
  obtain ⟨T,hT,hK⟩:=band_birth (n:=2) P ht ((field_eval ..).trans h.clean.zero) hR
  obtain ⟨s,hs,hS⟩:=Hopf.stable_test P ht hp (lt_min hT hL)
  have hs':s<T:=hs.2.trans_le (min_le_left ..)
  refine ⟨s,⟨hs.1,hs.2.trans_le (min_le_right ..)⟩,?_⟩
  have hv:0<(a.mark (codeP p)).2:=by rw [a.point];exact h.pos
  have hg:Good (param (codeP p)):=by simpa using h.toGood
  filter_upwards [hw.eventually he,((Hopf.params.tendsto _).comp hw).eventually (hK.and (near_good ht)),
    hw.eventually hS,h.hits a hs.1,hg.near,a.reg.continuousAt.snd.eventually_mem (Ioi_mem_nhds hv),a.solved]
    with v he hK hS hk hg hy hz
  constructor
  · intro hr;exact ⟨hr.height,turn hr hy hz hk⟩
  rintro ⟨hh,t,h₁,h₂⟩
  have h₀:vel (c v).1 (c v).2=0:=(evalu ..).symm.trans hz
  have hB:0<(field (c v).1).trace (c v).2*sign b:=by
    change 0<(field (model (param v))).trace (a.mark v)*sign b
    rw [model_field,←side_mul]
    apply hg.heat hy hz
    rwa [height_eq hg.range,Shelf.height_form]
  refine hg.rig hy (he ⟨h₀,by rwa [field_trace] at hB⟩ ?_)
  have hn:0<Hopf.displacement (c v) t*(-sign b):=by
    simp only [Hopf.displacement,c,model_field,mul_neg]
    exact neg_pos.mpr h₂
  have hX:=(field_eval ..).trans h₀
  obtain ⟨hR,hK'⟩:=hK.1 hX
  have hG:=hK.2 hX
  obtain ⟨z,hz,hQ⟩:=((show ∀ᶠr in 𝓝[>] (0:ℝ),r∈Ioo 0 t from Ioo_mem_nhdsGT h₁.1).and
    ((inner_sign hG hB).filter_mono nhdsWithin_le_nhds)).exists
  have h₃:Bands (Hopf.displacement (c v)) 0 (sign b) z:=
    Bands.start hz.1 (hQ (hR _ ⟨hz.1,hz.2.trans (h₁.2.trans hs')⟩))
  apply hK' _ hs' _
  exact (h₃.next hz.2 hn).next h₁.2 (by simpa using hS h₀)
end Twig
end Arch
end Chambers.Ascend.Dune
