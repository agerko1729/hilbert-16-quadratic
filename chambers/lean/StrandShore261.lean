import StrandStencil261

/-! Every interior launch leaves the
    strip at its lower cross-section. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Strand.March
open Chambers.Lift
theorem path (f:Coeff) (x:Plane):Continuous (go f x):=
  continuous_iff_continuousAt.mpr fun t=>(ode f x t).continuousAt
theorem moving_point (f:Coeff) (t:ℝ):Continuous (fun x=>go f x t):=
  regular.comp (f:=fun x:Plane=>((f,x),t)) ((continuous_const.prodMk continuous_id).prodMk continuous_const)
namespace Strip
variable {x:Plane} {s:Strip} {f:Coeff}
def stops (s:Strip) (f:Coeff) (x:Plane):=Ici (0:ℝ)∩ (go f x ⁻¹' s.inside)ᶜ
def stop (s:Strip) (f:Coeff) (x:Plane):=sInf (s.stops f x)
def shore (s:Strip) (f:Coeff) (x:Plane):=go f x (s.stop f x)
theorem earliest {t:ℝ} (ht:0≤t) (hi:go f x t∉s.inside):s.stop f x≤t:=
  csInf_le ⟨0,fun _ h=>h.1⟩ ⟨ht,hi⟩
theorem before {t:ℝ} (ht:t∈Ico 0 (s.stop f x)):go f x t∈s.inside:=
  by_contra fun h=>ht.2.not_ge (earliest ht.1 h)
structure Pass (s:Strip) (f:Coeff) (x:Plane):Prop where
  pos:0<s.stop f x
  all:∀ t∈Icc 0 (s.stop f x),go f x t∈s.body
  level:(s.shore f x).2=s.low
  left:0<s.D (s.shore f x)
  right:0<s.E (s.shore f x)
  tight:s.D (s.shore f x)≤s.D x

theorem Sound.pass (h:Sound s f) (hx:x∈s.inside):Pass s f x:=by
  have hc:IsClosed (s.stops f x):=isClosed_Ici.inter ((h.open_inside.preimage (path ..)).isClosed_compl)
  have he:(s.stops f x).Nonempty:=by
    by_contra hn
    have ha(t:ℝ) (ht:0≤t):go f x t∈s.body:=s.nested (by_contra fun he=>hn ⟨t,ht,he⟩)
    obtain ⟨t,ht,hg⟩:=((eventually_ge_atTop 0).and (eventually_gt_atTop (s.N/(s.κ*s.E x)))).exists
    have hg':=(div_lt_iff₀ (mul_pos h.pos hx.2.2)).mp hg
    have hd:=h.grows ht (fun u hu=>ha u hu.1)
    have hb:=(h.bound _ (ha t ht)).1
    have hl:=mul_le_mul_of_nonneg_right (Real.add_one_le_exp (s.κ*t)) hx.2.2.le
    linarith only [hd,hb,hl,hg',hx.2.2]
  have hh:s.stop f x∈s.stops f x:=hc.csInf_mem he ⟨0,fun _ hh=>hh.1⟩
  have ht:0<s.stop f x:=lt_of_le_of_ne hh.1 fun e=>by
    have hi:=hh.2
    rw [←e] at hi
    exact hi (by rwa [mem_preimage,zero])
  have hu:∀ t∈Icc 0 (s.stop f x),go f x t∈s.body:=by
    have hm:Ico 0 (s.stop f x)⊆go f x ⁻¹' s.body:=fun _ ht=>s.nested (before ht)
    have hv:=closure_minimal hm (h.closed.preimage (path ..))
    rwa [closure_Ico ht.ne] at hv
  have hl:0<s.D (s.shore f x):=(mul_pos (Real.exp_pos _) hx.2.1).trans_le (h.lower ht.le hu)
  have hr:0<s.E (s.shore f x):=(mul_pos (Real.exp_pos _) hx.2.2).trans_le (h.grows ht.le hu)
  have hd:s.shore f x∈s.body:=hu _ (right_mem_Icc.mpr ht.le)
  have hz: (s.shore f x).2<s.high:=hd.1.2.lt_of_ne fun e=>hl.ne' (h.tight _ hd e)
  refine ⟨ht,hu,?_,hl,hr,h.upper ht.le hu⟩
  exact le_antisymm (le_of_not_gt fun he=>hh.2 ⟨⟨he,hz⟩,hl,hr⟩) hd.1.1
end Strip
end Chambers.Strand.March