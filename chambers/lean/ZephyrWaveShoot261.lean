import ZephyrWaveJoin261
import ZephyrWaveChoice261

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
variable {b:Dike.Grid c}
theorem cone (h:Quiet (Stream.Rill.body c u) m x) (a:Scene (Stream.Rill.body c u) m) (hd:dives a x d):
    ∀ᶠz:(Base×ℝ)×ℝ in 𝓝 ((u,x),0),0<z.2→(∃m,Stone f (Stream.Rill.body c z.1.1) m z.1.2)→Can f c z.1.1 d z.2:=by
  let F:=fun z:((Base×ℝ)×ℝ)×ℝ=>(((Stream.Rill.frame c z.1.1.1,z.1.1.2),z.1.2),crosswind c (pathD d z.2))
  have hc:Continuous F:=by unfold F Stream.Rill.frame crosswind pathD;fun_prop
  have hj:∀ᶠz:(Base×ℝ)×ℝ in 𝓝 ((u,x),0),∀r∈Icc (0:ℝ) 1,
      0<z.2→(∃m,Stone f (Stream.Rill.body c z.1.1) m z.1.2)→
      Touch 1 true f (Stream.Rill.frame c (z.1.1+z.2 • pathD d r))→Rig 1 true (Stream.Rill.body c (z.1.1+z.2 • pathD d r)):=by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro r hr
    have hh:=h.dips (f:=f) a (crosswind c (pathD d r)) (dives.path h a hd hr)
    rw [record] at hh
    filter_upwards [(hc.tendsto (((u,x),0),r)).eventually hh] with z hz
    simp only [Stream.Rill.body,frame_add]
    exact hz
  exact hj.mono (fun _ hs ht hu y hy=>hs _ hy ht hu)
theorem shoot (h:Quiet (Stream.Rill.body c u) m x) (a:Scene (Stream.Rill.body c u) m) (hs:Approach f b e u x)
    (he:Buffer c b.T e) (hm:¬Home f) (hl:c.A≤u.1):∃v∈hill f b e,u.1<v.1:=by
  obtain ⟨k,w⟩:=rules h.toSun h.small h.hit h.cold h.flat.le
  have hv:=hs.valid w
  have hg:=hs.soft w.toSun
  obtain ⟨d,hd,hp,hK,hH⟩:=steer a h hv (he.move rfl) hg rfl rfl
  let F:=fun y:Base×ℝ=>y.1+y.2 • d
  have hreg:ContDiff ℝ 1 F:=by unfold F;fun_prop
  have h₀:F (u,0)=Stream.Rill.read (Stream.Rill.body c u):=by simp [F,read_body w.toSun]
  have hD:HasDerivAt (fun t=>F (u,t)) d 0:=by
    simpa [F] using ((hasDerivAt_id' (0:ℝ)).smul_const d).const_add u
  have hV:=b.protects w rfl rfl hv hK hreg.contDiffAt h₀ hD
  have hJ:=steps b.orig.toSun w.toSun hg hH he.step.le hp
  have hN:Tendsto F (𝓝 (u,0)) (𝓝 u):=by simpa [F] using hreg.continuous.tendsto (u,0)
  have hL:Tendsto (fun y:(Base×ℝ)×ℝ=>(y.1.1,y.2)) (𝓝 ((u,x),0)) (𝓝 (u,0)):=
    (continuous_fst.fst.prodMk continuous_snd).tendsto _
  obtain ⟨T,hT,hR⟩:=prod_radius ((cone (f:=f) h a hd).and (hL.eventually (hV.and (hJ.and (hN.eventually k.near)))))
  obtain ⟨t,ht,ht'⟩:=exists_between hT
  have hx:u.1<(F (u,t)).1:=lt_add_of_pos_right _ (mul_pos ht hp)
  have hc:Continuous (fun y:Base×ℝ=>(F (y.1,t)).1):=by unfold F;fun_prop
  obtain ⟨z,⟨m,hz,_,hw,hi⟩,hQ,hu⟩:=(hs.and_eventually (hR.and ((hc.continuousAt (x:=(u,x))).eventually_const_lt hx))).exists
  have hS:=join hz ht (fun y hy=>(hQ y (by rw [abs_of_pos hy.1];exact hy.2.trans_lt ht')).1 hy.1 ⟨_,hz⟩)
  obtain ⟨_,hB,hG,hp⟩:=hQ t (by rw [abs_of_pos ht];exact ht')
  have hw':b.Valid (Stream.Rill.body c (F (z.1,0))):=by simpa [F] using hw
  obtain ⟨v,hv,hh⟩:=recover hp (hB ht hw').valid (hG ht hi) hS hm (hl.trans hu.le)
  exact ⟨v,hv,hh.symm ▸ hu⟩
end Tidepool

end Zephyr
end Chambers.Ascend.Dune
