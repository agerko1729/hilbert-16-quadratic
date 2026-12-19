import AscendDuneSpurSoft261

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

namespace Arc
open FourCycles Confinement Restoration One.Stable
open Load (Thread)
variable {b:Positive.Profile} {E:ℝ}

open FourCycles.Variation (κ)
open Motion (col Q)
open Joint (loc)

namespace Loom
open Knit (Key put key)
variable {u w:Shelf.Site} {D:Shelf.Site→ℝ}

namespace Spur
open scoped ContDiff
local notation "bp"=>Ascend.base
variable {a:Scene p m}
local notation "atp"=>Joint.loc

namespace Close
open Motion (Fix)
variable {y L R :ℝ} {D G:ℝ→ℝ}

variable (a:Scene p m) {u:Shelf.Site}
def disc (u:Shelf.Site):=Δ (param u) (a.mark u)
structure District (L R:ℝ) (u:Shelf.Site):Prop extends Still (param u) (a.mark u) where
  side:LargerSide (param u)
  force:0<(param u).R (param u).A
  low:LowerHard (param u)
  smooth:∀t∈Icc L R,AnalyticAt ℝ a.gap (u,t)
  path:∀t∈Icc L R,HasRay (param u).field (a.mark u) t
  guard:∀t,Cross (param u) (a.mark u) t→t∈Ioo L R
  inside:0<disc a u L
  outside:disc a u R<0

theorem covers (j:Tip p m x) (h:Still p m) (hg:Top p)
    {S:Set ℝ} (hS:S∈𝓝 x):∃L R,x∈Ioo L R ∧ Icc L R⊆S ∧ ∀ᶠu in 𝓝 (codeP p),District a L R u:=by
  obtain ⟨hD,hT⟩:=a.reg h.toSun j.edge.ray j.edge.zero
  obtain ⟨U,hU,V,hV,hW⟩:=mem_nhds_prod_iff.mp (hD.eventually_analyticAt.and hT)
  obtain ⟨l,r,⟨hl,hr⟩,hv⟩:=mem_nhds_iff_exists_Ioo_subset.mp (inter_mem hS hV)
  have hG:AnalyticAt ℝ (Δ p m) x:=(j.edge.ray.regular j.edge.zero).1.sub analyticAt_id
  have he:Δ p m x=0:=sub_eq_zero.mpr j.edge.fix
  obtain ⟨L,hL,hLL⟩:=((show ∀ᶠt in 𝓝[<] x,t∈Ioo l x from Ioo_mem_nhdsLT hl).and
    (higher₃ hG he j.flat j.second j.third)).exists
  obtain ⟨R,hR,hRR⟩:=((show ∀ᶠt in 𝓝[>] x,t∈Ioo x r from Ioo_mem_nhdsGT hr).and
    (falling₃ hG he j.flat j.second j.third)).exists
  have hx:x∈Ioo L R:=⟨hL.2,hR.1⟩
  have hX:L≤R:=(hx.1.trans hx.2).le
  have hr:Icc L R⊆S∩V:=fun _ he=>hv ⟨hL.1.trans_le he.1,he.2.trans_lt hR.2⟩
  have hc (t:ℝ) (ht:t∈Icc L R):ContinuousAt (fun u=>disc a u t) (codeP p):=
    (hW (a:=(codeP p,t)) ⟨mem_of_mem_nhds hU,(hr ht).2⟩).1.continuousAt.comp (f:=fun u=>(u,t)) (x:=codeP p) (continuousAt_id.prodMk continuousAt_const)
  have h₀:0<disc a (codeP p) L:=by simpa [disc,a.point]
  have h₁:disc a (codeP p) R<0:=by simpa [disc,a.point]
  have hs:Still (param (codeP p)) (a.mark (codeP p)):=by simpa [a.point]
  have hy:0<(codeP p).2.2.2:=(wide_alpha j.side).mp (alpha j.toRed j.side)
  have hk:=a.robust (Q:=fun v=>v.2∈Ioo L R) h j.hot.ne' (fun y he=>by
    rw [only j he];exact continuousAt_snd.eventually_mem (Ioo_mem_nhds hx.1 hx.2))
  refine ⟨L,R,hx,fun _ hh=>(hr hh).1,?_⟩
  filter_upwards [hs.near a.smooth.continuousAt,a.solved,hs.toGood.top_near (by simpa) hs.safe,
    Shelf.valid (v:=codeP p) (by simpa using j.side) (by simpa using j.beta),
    continuousAt_snd.snd.snd.eventually_mem (Ioi_mem_nhds hy),hU,hk,
    (hc L ⟨le_rfl,hX⟩).eventually_mem (Ioi_mem_nhds h₀),(hc R ⟨hX,le_rfl⟩).eventually_mem (Iio_mem_nhds h₁)]
    with w hs he ht hh hA hU hK hL hR
  have hA':0<(param w).R (param w).A:=by rw [height_eq hh.1.hp,Shelf.height_form];exact hA
  exact ⟨hs he,hh.1,hA',ht.lower,fun t hz=>(hW (a:=(w,t)) ⟨hU,(hr hz).2⟩).1,
    fun t hz=>(hW (a:=(w,t)) ⟨hU,(hr hz).2⟩).2,hK,hL,hR⟩

namespace District
variable {a} (h:District a L R u)
include h
theorem analytic (t:ℝ) (ht:t∈Icc L R):AnalyticAt ℝ (disc a u) t:=
  (h.smooth t ht).comp (f:=fun t=>(u,t)) (x:=t) (analyticAt_const.prod analyticAt_id)
theorem cross (ht:x∈Ioo L R) (he:disc a u x=0):Cross (param u) (a.mark u) x:=
  ⟨h.zero,h.upper,h.path x (Ioo_subset_Icc_self ht),sub_eq_zero.mp he⟩
theorem sure (ht:∀t∈Ioo L R,disc a u t=0→deriv (disc a u) t<0)
    (hh:Touch n false f u):Rig n false (param u):=by
  apply Channel.coax h.toGood h.side.theta h.force h.safe _ h.low (by simpa using hh)
  intro z hz he _ r hr
  have hw:=h.toSun.upper_eq h.pure h.upper h.zero hz he
  subst z
  exact (ht r (h.guard r hr) (sub_eq_zero.mpr hr.fix)).ne
theorem seeds (hr:Rig 1 false (param u)):∃x,Soft (disc a u) L R x:=by
  obtain ⟨m,z,hg⟩:=hr
  rw [h.toSun.upper_eq h.pure h.upper h.zero hg.up hg.zero] at hg
  obtain ⟨x,he,hd⟩:=hg.falls
  exact ⟨x,sole (fun _ he=>(h.analytic _ he).continuousAt.continuousWithinAt) h.inside h.outside (h.guard _ he)
    (sub_eq_zero.mpr he.fix) (hd x le_rfl he).le (fun _ hv hh=> hg.toGlass.ones (h.cross hv hh) he)⟩
theorem bend (hm:Bend (param u) z x) (he:iteratedDeriv 2 (Δ (param u) z) x<0):∃r,Soft (disc a u) L R r:=by
  have hy:=h.toSun.upper_eq h.pure h.upper h.zero hm.edge.pos hm.edge.zero
  subst z
  exact negative h.analytic h.inside h.outside (h.guard x hm.edge) (sub_eq_zero.mpr hm.edge.fix) hm.flat he
    (larger_bound h.side h.away.le hm.hot (alpha hm.toRed h.side) (enclosed_good hm.edge.surrounds h.zero) h.upper
      h.path h.inside h.outside.ne)
end District

end Close

end Spur
end Loom
end Arc
end Arch
end Chambers.Ascend.Dune
