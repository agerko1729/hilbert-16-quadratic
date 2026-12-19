import AscendDuneArchHalo261
import AscendDuneArchStepHigh261
import AscendDuneArchShortcut261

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

theorem segment_fits {P:Plane→Prop} {r:ℝ→ℝ} (h:Tendsto r (𝓝 t) (𝓝 t))
    (hp:∀ᶠu in 𝓝 (t,t),P u):∀ᶠs in 𝓝 t,∀x∈Icc s (r s),P (r s,x):=by
  obtain ⟨a,ha,b,hb,hsub⟩:=mem_nhds_prod_iff.mp hp
  obtain ⟨c,d,ht,hI⟩:=mem_nhds_iff_exists_Ioo_subset.mp hb
  have he:=Ioo_mem_nhds ht.1 ht.2
  filter_upwards [he,h.eventually he,h.eventually ha] with u hu hv hw x hx
  exact hsub ⟨hw,hI ⟨hu.1.trans_le hx.1,hx.2.trans_lt hv.2⟩⟩

def Pass (p:Params) (k T x:ℝ):=x∈Ico (0:ℝ) 1 ∧ largeRadius p<walk p x ∧ 0<shove p k T x ∧ Ahead (slide p k T x)
theorem pass (h:Sun p) (hθ:p.θ<0) (hn:room p p.A≠0) (ht:t∈Ioo (0:ℝ) 1) (hs:Ascend.score (line p t)=0)
    (hp:Peak (line p t)) (hr:Good (line p t)):
    ∃k>0,∀ᶠs in 𝓝 t,largeRadius p<walk p s ∧ ∀x∈Icc s (target p k s),Pass p k (target p k s) x:=by
  have ha:largeRadius p<walk p t:=hp.2
  have hx:idx p <walk p t:=(hierarchy h hp.1).1.trans ha
  have hy:=place h (Ioo_subset_Icc_self ht)
  have hu:=runs h hn (Ioo_subset_Ico_self ht)
  have hU:0<velocity p t:=hu.track.pos
  have hJ:=jump_pos h hθ hx ha
  let k:ℝ:=jump p (walk p t)*velocity p t/2
  have hk:0<k:=by dsimp [k];positivity
  have hV:0<shove p k t t:=by
    have hv:k/velocity p t=jump p (walk p t)/2:=by unfold k;field_simp
    rw [shove,hv,sub_self,mul_zero,mul_zero,zero_div,add_zero]
    linarith only [hJ]
  have hw:ContinuousAt (walk p) t:=by unfold walk;fun_prop
  have hz:=zero_period h hx (Ioo_subset_Icc_self ht) hs
  have hT:target p k t=t:=by simp [target,hz]
  have hS:slide p k t t=line p t:=by rw [←starts hk.ne',hT]
  have hR:Tendsto (target p k) (𝓝 t) (𝓝 t):=by
    have hv:ContinuousAt (target p k) t:=
      continuousAt_id.add (((travel h hy).sub ((starD h hx).continuousAt.comp hw)).div_const k)
    simpa only [hT] using hv.tendsto
  have hv:ContinuousAt (fun u:Plane=>shove p k u.1 u.2) (t,t):=by
    have he:=tail h hx
    have hC:ContinuousAt (fun u:Plane=>walk p u.2) (t,t):=by unfold walk;fun_prop
    have hD:ContinuousAt (fun u:Plane=>velocity p u.2) (t,t):=by
      have h₁:=h.k_pos
      have h₂:=sub_pos.mpr ht.2
      unfold velocity;fun_prop (disch:=dsimp;positivity)
    unfold shove jump
    fun_prop (disch:=dsimp;positivity)
  have hG:ContinuousAt (fun u:Plane=>codeP (slide p k u.1 u.2)) (t,t):=by
    have hC:ContinuousAt (fun u:Plane=>walk p u.2) (t,t):=by unfold walk;fun_prop
    have hD:ContinuousAt (fun u:Plane=>star p (walk p u.2)) (t,t):=by
      have h₁:=tail h hx
      unfold star;fun_prop (disch:=dsimp;positivity)
    simp only [slide,sweep,recorded,chart,slider];fun_prop
  have hF:=ahead (hr.rest (zeros h hy).1) hp hs
  rw [←hS] at hF
  have hW:∀ᶠs in 𝓝 t,largeRadius p<walk p s:=hw.eventually_mem (Ioi_mem_nhds ha)
  refine ⟨k,hk,hW.and (segment_fits (P:=fun u=>Pass p k u.1 u.2) hR ?_)⟩
  have hm:ContinuousAt (Prod.snd:Plane→ℝ) (t,t):=continuousAt_snd
  filter_upwards [hm.eventually_mem (Ioo_mem_nhds ht.1 ht.2),hm.eventually hW,hv.eventually_mem (Ioi_mem_nhds hV),
    hG.eventually hF] with u hu hh hk hg
  exact ⟨Ioo_subset_Ico_self hu,hh,hk,by simpa using hg⟩
end Arch

end Chambers.Ascend.Dune
