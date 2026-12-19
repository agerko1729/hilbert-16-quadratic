import AscendDuneGood261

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
namespace Sheet
open Restrict (StepsIn)

def ringAt (a : Plane) : Set Hopf.Mark := {w | ∃v:Shelf.Site,
  v.1=a ∧ Good (param v) ∧ 0<w.2.2 ∧ model (param v)=w.1}
def lift (v : Shelf.Site) (t : ℝ) : Shelf.Site := (v.1,v.2.1,v.2.2.1,t)
def changeA (v : Shelf.Site) (t : ℝ) : Shelf.Site := (v.1,v.2.1+t,v.2.2)
def zmark (v : Shelf.Site) := (model (param v),vertex (param v))
theorem changeA_reg : Tendsto (changeA v) (𝓝 0) (𝓝 v) := by
  have hg : Continuous (changeA v) := by unfold changeA;fun_prop
  simpa [changeA] using hg.tendsto 0
theorem lift_reg (hv : v.2.2.2=0) : Tendsto (lift v) (𝓝 0) (𝓝 v) := by
  have hg : Continuous (lift v) := by unfold lift;fun_prop
  simpa [lift,←hv] using hg.tendsto 0
theorem zmark_reg (hv : 0<v.1.1) : ContinuousAt zmark v :=
  (Shelf.works hv).prodMk (Shelf.vertex_good hv).continuousAt
theorem sign_freq (b : Bool) : ∃ᶠ t in 𝓝 (0:ℝ),side b t := by
  cases b
  · exact (show ∃ᶠ t in 𝓝[>] (0:ℝ),t∈Ioi 0 from eventually_mem_nhdsWithin.frequently).filter_mono nhdsWithin_le_nhds
  exact (show ∃ᶠ t in 𝓝[<] (0:ℝ),t∈Iio 0 from eventually_mem_nhdsWithin.frequently).filter_mono nhdsWithin_le_nhds

theorem tune (h : Good (param v)) (hv : v.2.2.2=0) (b : Bool) :
    ∃ᶠ w in 𝓝 (zmark v),StepsIn (ringAt v.1) (sign b) 0 w := by
  have hf := h.sheet hv
  have hq : 0<v.1.1 := h.left
  obtain ⟨r,h₀,hr,hz,_⟩ := Shelf.branch hq h.pos hf.zero hf.positive
  have hd : 0<(r v).2 := by rw [h₀];exact h.pos
  have hh : Tendsto (fun w=>(model (param w),r w)) (𝓝 v) (𝓝 (zmark v)) := by
    unfold zmark;rw [←h₀]
    exact (Shelf.works hq).prodMk hr.continuousAt
  intro hn
  have hw := (hh.eventually hn).and (h.near.and (hz.and (hr.continuousAt.snd.eventually_mem (Ioi_mem_nhds hd))))
  obtain ⟨t,ht,hl,hk,he,hy⟩ := ((sign_freq b).and_eventually ((lift_reg hv).eventually hw)).exists
  have hu : side b ((param (lift v t)).R (param (lift v t)).A) := by rw [height_eq hk.range,Shelf.height_form];exact ht
  have ha := (side_mul _).mp (hk.heat hy he hu)
  rw [trace] at ha
  exact hl ⟨⟨(evalu ..).symm.trans he,ha⟩,lift v t,rfl,hk,hy,rfl⟩

theorem one (h : Good (param v)) (hv : v.2.2.2=0)
    (hs : Hopf.first (model (param v)) (vertex (param v))*sign b<0) :
    StepsIn (ringAt v.1) (sign b) 1 (zmark v) := by
  have hf := h.sheet hv
  have he := (evalu ..).symm.trans hf.zero
  obtain ⟨hz,ht,P,hP,_⟩ := Hopf.steps_one he ((trace ..).symm.trans hf.weak) (h.pure _ he) hs
  exact ⟨hz,ht,P,hP,tune h hv b⟩

theorem eject (hs : StepsIn (ringAt v.1) (sign b) (n+1) (zmark v))
    (hc : Hopf.Clean (model (param v)) (vertex (param v))) :
    ∃d : Params, Rig (n+1) b d ∧ d.θ=(param v).θ := by
  obtain ⟨⟨f,m⟩,⟨w,hw,h,hy,he⟩,hu⟩ := (Restrict.reaches hs hc).exists
  change model (param w)=f at he
  subst f
  exact ⟨_,h.rig hy hu,by unfold Params.θ Params.k Shelf.form;dsimp;rw [hw]⟩

end Sheet
end Chambers.Ascend.Dune
