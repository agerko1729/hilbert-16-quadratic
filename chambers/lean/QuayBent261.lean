import QuayPerturb261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Quay
open FourCycles Confinement One.Stable
open Ascend Ascend.Basin
open Bautin (model)
open Ascend.Basin.Vale (Pin echo)
variable {p:Params} {m:Plane} {x y s t l r L I J:ℝ} {a:Patch→Plane} {u v d:Patch} {f:Coeff}
open Sct.Jump (Site Node F decode D dr dr_eq Hit returns window)
open Sct.Jump.Shoal.Keel (Shelf Visits)
open Sct.Jump (B Knot)
open Sct.Jump.Wire.Flex (Panel)
variable {c:Knot v} {z:ℝ}
open Sct.Jump.Reed (lane begin analytic derivative)
open Sct.Jump (scalar)
open Sct.Jump.Reed (edge alpha value)
open FourCycles.Restoration Ascend.Motion
open ChamberSourceVariation (ray)
open Sct.Jump (g g₀ g_smooth view_eq ratio_eq cols)
open Sct.Jump (Guide Rising tune tune_zero)

namespace Strong
def Bent (a:Site→Plane) (v:Site) (x:ℝ):=D a (x,v)=0 ∧ deriv (scalar a v) x<0
theorem Bent.left (h:Bent a v x) (hl:l<x):∃t∈Ioo l x,0<D a (t,v):=by
  obtain ⟨t,ht,hv⟩:=prior hl ((eventually_nhdsWithin_sign_eq_of_deriv_neg h.2 h.1).filter_mono nhdsWithin_le_nhds)
  exact ⟨t,ht,sign_eq_one_iff.mp (hv.trans (sign_pos (sub_pos.mpr ht.2)))⟩
theorem Bent.right (h:Bent a v x) (hr:x<r):∃t∈Ioo x r,D a (t,v)<0:=by
  obtain ⟨t,ht,hv⟩:=later hr ((eventually_nhdsWithin_sign_eq_of_deriv_neg h.2 h.1).filter_mono nhdsWithin_le_nhds)
  exact ⟨t,ht,sign_eq_neg_one_iff.mp (hv.trans (sign_neg (sub_neg.mpr ht.1)))⟩
def path (g:Guide a v x) (t:ℝ):=g.aim ((x,v),t)
@[simp] theorem root (g:Guide a v x):path g 0=v:=g.aim_zero
theorem bend (k:Peak v a) (g:Guide a v x) (hx:Critical a v x):
    ∀ᶠ t in 𝓝[<] (0:ℝ),Bent a (path g t) x:=by
  have hd:=col_D (a:=Sct.Jump.rad) (k.at_hit hx.1) (g.lifting x) (by simp)
  have ht:0<deriv (fun t=>dr a (x,path g t)) 0:=hd.deriv.trans_gt (g.slope hx)
  have h₀:dr a (x,path g 0)=0:=by rw [root];exact hx.2
  have hc:Tendsto (fun t:ℝ=>((x,v),t)) (𝓝[<] 0) (𝓝 ((x,v),0)):=
    (continuousAt_const.prodMk continuousAt_id).tendsto.mono_left nhdsWithin_le_nhds
  have hy:Tendsto (fun t:ℝ=>(x,path g t)) (𝓝[<] 0) (𝓝 (x,v)):=by
    simpa only [path,g.aim_zero] using (g.lifting x).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [hc.eventually (g.hold hx),hy.eventually (k.at_hit hx.1).eventually_analyticAt,
    down_sign (q:=fun t=>dr a (x,path g t)) h₀ ht] with t he hr hh
  exact ⟨he.trans (sub_eq_zero.mpr hx.1.fix),(dr_eq hr.differentiableAt).symm.trans_lt hh⟩
theorem bent (k:Peak v a) (ha:0<(decode v).α) (hx:Critical a v x) (hy:Critical a v y)
    (hf:iteratedDeriv 2 (scalar a v) x=0):
    ∃ᶠ w in 𝓝 v,Bent a w x ∧ (y<x→0<D a (y,w)) ∧ (x<y→D a (y,w)<0):=by
  obtain ⟨g,_⟩:=guide k ha hx hf
  have h₀:D a (y,path g 0)=0:=by rw [root];exact sub_eq_zero.mpr hy.1.fix
  have hd:=effect k hy (root g) (g.lifting y)
  have hm:∀ᶠ t in 𝓝[<] (0:ℝ),y<x→0<D a (y,path g t):=by
    by_cases h:y<x
    · exact (up_sign (q:=fun t=>D a (y,path g t)) h₀ (hd.deriv.trans_lt (g.left _ hy h))).mono fun _ h _=>h
    exact Eventually.of_forall fun _ hz=>(h hz).elim
  have hn:∀ᶠ t in 𝓝[<] (0:ℝ),x<y→D a (y,path g t)<0:=by
    by_cases h:x<y
    · exact (down_sign (q:=fun t=>D a (y,path g t)) h₀ (hd.deriv.trans_gt (g.right _ hy h))).mono fun _ h _=>h
    exact Eventually.of_forall fun _ hz=>(h hz).elim
  have ht:Tendsto (path g) (𝓝[<] 0) (𝓝 v):=by
    unfold path
    simpa only [g.aim_zero] using (g.lifting x).continuousAt.snd.tendsto.mono_left nhdsWithin_le_nhds
  exact ht.frequently ((bend k g hx).and (hm.and hn)).frequently
end Strong
end Chambers.Quay
