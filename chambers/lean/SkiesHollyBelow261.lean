import SkiesHollyTouch261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Holly
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Ascend.Shelf (grade)
variable {v:Deck} {p:Params} {f:Coeff} {x y:ℝ}
local notation "δ" => FourCycles.Confinement.delta
open ChamberWeakBound (X)
open Dune (Rest Sun)
open Larch (Bank Proper Sap Grove)

variable {m:Plane} {I J L R:ℝ}
open FourCycles FourCycles.One.Stable
open FourCycles.Confinement (disk_return horiz)
open Vale (Core Under)

variable {b:ℝ}

open Sycamore (Twin Plot Banked Pass)
variable {g:ℝ→Params} {t s:ℝ} {n:ℝ→Plane}

variable {a r u:ℝ}

variable {d:ℝ}

open Ascend.Motion (col)
open Ascend.Joint
open FourCycles.Restoration FourCycles.Confinement
theorem climb_add (p:Params) (d s t:ℝ):climb (climb p d t) d (s-t)=climb p d s:=by
  unfold climb;dsimp;congr 1 <;> ring
theorem climb_rate (p:Params) (d t x:ℝ):
    HasDerivAt (fun s=>loc (climb p d (s-t)) x) (shear+d • bias) t:=by
  have hs:HasDerivAt (fun s:ℝ=>s-t) 1 t:=(hasDerivAt_id t).sub_const t
  have he:HasDerivAt (fun s=>loc (climb p d (s-t)) x) (0,0,1,d*1) t:=
    (hasDerivAt_const _ x).prodMk ((hasDerivAt_const _ p.A).prodMk ((hs.const_add p.e).prodMk ((hs.const_mul d).const_add p.j)))
  simpa [shear,bias] using he
theorem Touch.below (h:Touch p (n t) x) (hc:ContinuousAt n t) (hd:0<d)
    (ha:∀ᶠs in 𝓝[<] t,Alone (climb p d (s-t)) (n s)):Below p (n t) x:=by
  let z:=fun s=>loc (climb p d (s-t)) x
  have hv:z t=loc p x:=by simp [z,climb_zero]
  have hk:HasDerivAt z (shear+d • bias) t:=climb_rate p d t x
  have hh:Tendsto (fun s=>((z s).2,n s)) (𝓝[<] t) (𝓝 (base p,n t)):=by
    have hz:= (hk.continuousAt.snd.prodMk hc).tendsto
    rw [hv] at hz;exact hz.mono_left nhdsWithin_le_nhds
  obtain ⟨a,he,hs,_,hu⟩:=Ascend.branch (p:=p) (v:=base p) h.span.bank.ne' h.pos h.zero h.toVessel.det
  have hD:AnalyticAt ℝ (gapD p a) (loc p x):=by
    have hx:Cross p (a (base p)) x:=he.symm ▸ h.hit
    exact (regular_ray (fit_reg p).contDiffAt.analyticAt hs hx.ray hx.zero).1
  have hr:HasDerivAt (fun s=>gapD p a (z s)) (col (gapD p a) (shear+d • bias) (loc p x)) t:=by
    rw [←hv];exact (hv.symm ▸ hD.differentiableAt.hasFDerivAt).comp_hasDerivAt t hk
  have he₀:gapD p a (z t)=0:=by
    rw [hv];change δ p.field (a (base p)) x=0;rw [he];exact sub_eq_zero.mpr h.hit.fix
  have hl:∀ᶠs in 𝓝[<] t,gapD p a (z s)<0:=by
    have hj:=hr.deriv.symm ▸ h.up hs he hd
    filter_upwards [(eventually_nhdsWithin_sign_eq_of_deriv_pos (f:=fun s=>gapD p a (z s)) hj he₀).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with u ha hh
    rw [sign_neg (sub_neg.mpr (show u<t from hh))] at ha
    exact sign_eq_neg_one_iff.mp ha
  intro b hb
  obtain ⟨R,hR,hS⟩:=Duets.longer h.hit
  have hS:Duets.Span p (n t) b x:=fun y hy=>hS _ ⟨hb.1.trans_le hy.1,hy.2.trans hR.le⟩
  obtain ⟨h₁,h₂⟩:=hS.near h.zero
  apply le_of_tendsto ((h₁ _ ⟨le_rfl,hb.2.le⟩).tendsto.comp hh)
  filter_upwards [hl,hh.eventually hu,ha,hh.eventually h₂] with s hl hu hs h₂
  have hm:a (z s).2=n s:=hu hs.zero
  change δ (climb p d (s-t)).field (a (z s).2) x<0 at hl
  rw [hm] at hl
  exact le_of_not_gt (fun e=>hl.not_gt (hs.signs hb.2 h₂ e.le))
end Chambers.Skies.Median.Haven.Holly