import AscendDuneLoomJoint261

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

namespace Ends
open FourCycles.Saddle
open ChamberFlightConvergence (Shrinks Returns)
open ChamberFlightRadius (euclid)
variable {q:ℕ→Params} {z:ℕ→Plane} {v:ℕ→Base} {r:ℕ→ℝ}

theorem subseq {L:(n:ℕ)→Loop (q n).field} {M:Loop p.field} {φ:ℕ→ℕ} (h:ChamberPeriodicLimit.Limit L M φ)
    (hz:∀n,z n∈range (L n).z):
    ∃a∈range M.z,∃ψ:ℕ→ℕ,StrictMono ψ ∧ Tendsto (z ∘ ψ) atTop (𝓝 a):=by
  have he (n:ℕ):∃t∈Icc (0:ℝ) 1,lap (L (φ n)) t=z (φ n):=by
    have he:=hz (φ n)
    rw [←lap_range,←(lap_per (L (φ n))).image_Icc zero_lt_one 0,zero_add] at he
    exact he
  choose t ht he using he
  obtain ⟨s,_,ψ,hψ,hv⟩:=isCompact_Icc.tendsto_subseq ht
  have hu:TendstoUniformly (fun n=>lap (L (φ (ψ n)))) (lap M) atTop:=
    fun s hs=>hψ.tendsto_atTop.eventually (h.uniform s hs)
  have hK:=hu.tendsto_comp (lap_deriv M s).continuousAt hv
  refine ⟨lap M s,by rw [←lap_range];exact mem_range_self _,φ ∘ ψ,h.mono.comp hψ,?_⟩
  exact hK.congr' (Eventually.of_forall fun n=>he (ψ n))

theorem chosen (j:Red p m x):∃ G P,G⊆upperHalfPlane ∧ Surrounds G m ∧ ReturnAt p.field G P x ∧
    1≤deriv P x ∧ launch m x∈G:=by
  obtain ⟨G,hg,hr⟩:=j.edge.ray.orbit j.edge.zero j.edge.fix
  have he:launch m x∈G∩markRay m:=hg.symm ▸ mem_singleton _
  have hv:=periodic_inside hr.periodic (enclosed_good j.edge.surrounds j.edge.zero) (horiz p) he.1
  have ht:=j.kink
  rw [Duets.D,delta_eq j.edge.ray j.edge.zero] at ht
  exact ⟨G,_,upper_orbit hr.periodic hv j.edge.zero j.edge.pos,hv,hr,sub_nonneg.mp ht,he.1⟩

theorem collapse {G:ℕ→Orbit} (h:Shrinks G m) (hz:Tendsto z atTop (𝓝 m))
    (hv:∀n,launch (z n) (r n)∈G n):Tendsto r atTop (𝓝 0):=by
  have he:Tendsto (fun n=>(launch (z n) (r n)).1) atTop (𝓝 m.1):=by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [h _ hε] with n hn
    let x:=launch (z n) (r n)
    change dist x.1 m.1<ε
    rw [Real.dist_eq,abs_lt]
    have hh:=ChamberFlightRadius.euclid_sq (x-m)
    simp only [Prod.fst_sub] at hh
    have hU:euclid (x-m)<ε:=hn _ (hv n)
    constructor <;> nlinarith only [hh,hU,sq_nonneg (x-m).2,ChamberFlightRadius.euclid_nonneg (x-m)]
  simpa [launch] using he.sub hz.fst_nhds

theorem radius (j:∀n,Red (q n) (z n) (r n)) (h:FullBox p b) (w:LargerSide p) (hs:Short p)
    (he:p.field.eval m=0) (ha:p.A≤m.2) (hz:Tendsto z atTop (𝓝 m))
    (hc:ChamberPeriodicLimit.converges (fun n=>(q n).field) p.field):
    ∃φ:ℕ→ℕ,StrictMono φ ∧ ∃x,Tendsto (r ∘ φ) atTop (𝓝 x) ∧
      ((x=0 ∧ p.field.trace m=0) ∨ Cross p m x):=by
  have soft:Soft p:=fun _ hh=>(hs _ hh).le
  have hd:=(h.cap_zero w soft he ha).2
  have hm:ChamberFlightGap.Clear true p m:=fun _ _ hx ht=>h.unique_zero w soft he ha ht hx
  choose G P hG hu hr ht hV using fun n=>chosen (j n)
  have H:Returns q z G true P r:=⟨fun n=>(j n).edge.zero,hu,hG,hr,Eventually.of_forall ht⟩
  rcases ChamberFlightConvergence.sequence H hc hz ⟨w.pos,w.left,w.right⟩ hd (gap_larger w) hm with hf|hf
  · exact ⟨id,strictMono_id,0,collapse hf.2 hz hV,.inl ⟨rfl,hf.1⟩⟩
  obtain ⟨_,_,L,hL,M,φ,hJ,_⟩:=hf
  obtain ⟨a,ha',ψ,hψ,hA⟩:=subseq (z:=fun n=>launch (z n) (r n)) hJ.limit (fun n=>by rw [(hL n).1];exact hV n)
  have hB:=hz.comp hψ.tendsto_atTop
  let x:=a.1-m.1
  have hx:Tendsto (r ∘ ψ) atTop (𝓝 x):=by simpa [launch,x,Function.comp_def] using hA.fst_nhds.sub hB.fst_nhds
  have hY:a.2=m.2:=tendsto_nhds_unique (by simpa [launch,Function.comp_def] using hA.snd_nhds) hB.snd_nhds
  have hi:launch m x=a:=by ext <;> simp [launch,x,hY]
  have ht:0<x:=by
    have hv:=ge_of_tendsto hx (Eventually.of_forall fun n=>(j (ψ n)).edge.ray.pos.le)
    apply hv.lt_of_ne
    intro he'
    obtain ⟨s,hs⟩:=ha'
    have hz:M.z s=m:=by rw [hs,←hi,←he'];simp [launch]
    exact M.regular s (by change p.field.eval (M.z s)=0;rw [hz,he])
  have hr:launch m x∈range M.z:=hi.symm ▸ ha'
  obtain ⟨_,_,hR⟩:=hJ.returns
  exact ⟨ψ,hψ,x,hx,.inr ⟨he,w.pos.trans_le ha,
    disk_return hR.periodic hJ.enclosed he (horiz p) ht hr _ ⟨ht,le_rfl⟩,
    periodic_fixed hR.periodic hJ.enclosed he (horiz p) ht hr⟩⟩
end Ends
end Loom
end Arc
end Arch

end Chambers.Ascend.Dune
