import AscendValeSeptic261
import AscendBasinMove261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin.Vale
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Motion
variable {p : Params} {m : Plane} {s r : ℝ}

open Shelf (grade)
open Focused (strength)
variable {z : Base}
def crest (p : Params) : Set Patch := {u|depth u=0 ∧ 0≤grade (form u) ∧ 5≤strength (form u)}
theorem grade_eq_zero (h : Mark p) : grade p=0 ↔ Hopf.first (model p) (vertex p)=0 := by
  rw [h.grade,←mul_eq_zero_iff_left h.range.1.ne',←h.first,mul_eq_zero_iff_left (pow_ne_zero _ h.freq_pos.ne')]
theorem near_sheet' (h : Index p) (ha : 0<p.A) (hs : 5≤Focused.strength p)
    (hf : 2*(1+p.A)*p.θ<p.β) (hz : p.α=0) (hv : 0≤score p) : Mark p := by
  have ht := add_pos zero_lt_one ha
  have hk := h.k_pos
  have hw : p.f p.p=(p.k-p.q*p.A)/(p.k*(1+p.A)^2) := by
    unfold Params.f Params.p;field_simp;unfold Params.k;ring
  have hcut : p.β*p.f p.p≤p.θ := by
    rw [hw,←mul_div_assoc,div_le_iff₀ (mul_pos hk (sq_pos_of_pos ht))]
    unfold score at hv;linarith only [hv]
  have hb : p.θ<p.β := by linarith only [hf,h.theta,mul_pos ha h.theta]
  refine ⟨⟨h,hs,hz.ge,hf.le,hcut,?_,?_⟩,hz⟩
  · intro _;simpa [hz] using hcut
  intro _;rw [hz];exact (mul_pos ha (sub_pos.mpr hb)).le


theorem crest_near (h : Mark p) (hz : Hopf.first (model p) (vertex p)=0) :
    ∀ᶠ w in 𝓝 (code p),w∈crest p → Mark (form w) := by
  have hi := h.toArea.toIndex
  have ht : ContinuousAt (fun w : Patch => 2*(1+(form w).A)*(form w).θ) (code p) :=
    (continuousAt_const.mul (continuousAt_const.add continuousAt_snd.fst)).mul (theta_cont (v:=code p) hi)
  filter_upwards [Index.stays (v:=code p) hi,continuousAt_snd.fst.eventually_mem (Ioi_mem_nhds h.range.1),
    ht.eventually_lt (params_cont (v:=code p) hi h.range.1).2.1 (h.margin hz)] with w hi ha ht hw
  have hv : (form w).α=0 := by rw [Params.α,height_eq (hi.range ha),←depth,hw.1];simp
  apply near_sheet' hi ha hw.2.2 ht hv
  have he := hw.2.1
  unfold grade Shelf.power Shelf.red at he
  rw [(form w).interpolate_e ha hi.bank.ne',hv] at he
  unfold score;linarith only [he]

theorem lip (h : Mark p) (hz : Hopf.first (model p) (vertex p)=0) : p.q*p.A-p.k<0 := by
  have hv := h.below hz
  rw [Focused.u,lt_div_iff₀ (add_pos zero_lt_one h.range.1)] at hv
  unfold Params.k;linarith only [hv]

def mold (p : Params) (z : Base) : Patch :=
  let r := sheet₀ (p.q,p.C+z.1)
  let a := p.A+z.2.1
  let e := (r.C+(1+r.q)*r.t^2)*(1-a)-(z.2.2-r.k*(1+a)^2*r.θ)/(r.q*a-r.k)
  (angle r,a,e,ceiling r a e)

theorem mold_reg (h : Index p) (hh : p.q*p.A-p.k<0) : AnalyticAt ℝ (mold p) 0 := by
  have ht : p.q*(p.A+(0:Base).2.1)-(1-p.q)≠0 := by simpa only [Prod.snd_zero,Prod.fst_zero,add_zero,Params.k] using hh.ne
  apply ContDiffAt.analyticAt
  change ContDiffAt ℝ _ (fun z=>mold p z) _
  simp only [mold,sheet₀,angle,form,ceiling,Params.θ,Params.k,Params.t]
  fun_prop (disch:= assumption)

theorem mold_grade (h : p.q*(p.A+z.2.1)-p.k≠0) : grade (form (mold p z))=z.2.2 := by
  let r := sheet₀ (p.q,p.C+z.1)
  let a := p.A+z.2.1
  change (p.q*a-p.k)*((r.C+(1+r.q)*r.t^2)*(1-a)-((r.C+(1+r.q)*r.t^2)*(1-a)-
    (z.2.2-p.k*(1+a)^2*r.θ)/(p.q*a-p.k)))+p.k*(1+a)^2*r.θ=z.2.2
  have hv : p.q*a-p.k≠0 := h
  rw [sub_sub_cancel,mul_div_cancel₀ _ hv];ring

theorem mold_base (h : Mark p) (hz : Hopf.first (model p) (vertex p)=0) : mold p 0=code p := by
  have ht := (grade_eq_zero h).mpr hz
  unfold grade Shelf.power Shelf.red at ht
  have e : (p.C+(1+p.q)*p.t^2)*(1-p.A)-(0-p.k*(1+p.A)^2*p.θ)/(p.q*p.A-p.k)=p.e := by
    rw [sub_eq_iff_eq_add,add_comm p.e,←sub_eq_iff_eq_add,eq_div_iff (lip h hz).ne]
    linarith only [ht]
  unfold mold
  simp only [Prod.snd_zero,Prod.fst_zero,add_zero]
  change ((p.q,p.C),p.A,(p.C+(1+p.q)*p.t^2)*(1-p.A)-(0-p.k*(1+p.A)^2*p.θ)/(p.q*p.A-p.k),
    ceiling p p.A ((p.C+(1+p.q)*p.t^2)*(1-p.A)-(0-p.k*(1+p.A)^2*p.θ)/(p.q*p.A-p.k)))=code p
  rw [e,h.ceiling];rfl

end Chambers.Ascend.Basin.Vale
