import KeelPull261

/-! Strict pressure of a weighted variation
    even at a weak equilibrium. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal.Keel
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {a:Site→Plane} {x y z:ℝ} {c:Knot v}
open One.Stable (Drive)
def drive (v:Site):Drive:=⟨0,1,weight v⟩
@[simp] theorem ONE (v:Site) (y:ℝ):(drive v).eval y=y+weight v:=by simp [drive,Drive.eval]
theorem shifted (v:Site) (x:ℝ):decode (lane v x)=(drive v).shift (decode v) x:=by simp [lane,decode,drive,Drive.shift]
theorem response (k:Peak v a) (h:Unit a v x):0<deriv (fun t=>D a (x,lane v t)) 0:=by
  let m:=a ∘ lane v
  have hm:m 0=a v:=by simp [m]
  have hh:AnalyticAt ℝ m 0:=(show AnalyticAt ℝ a (lane v 0) by rw [begin];exact k.smooth).comp (analytic v 0)
  have hd:=h.2
  rw [dr_eq (k.at_hit h.1).differentiableAt,delta_eq h.1.ray k.eval,sub_eq_zero] at hd
  have he:=Drive.increases (g:=drive v) (p:=decode v) (x:=x) hh ⟨k.well.mode.1,k.q⟩
    (fun y hy=>by rw [ONE];exact add_pos hy (plus k.well).1) (by rw [hm,Drive.zero];exact h.1) (by rw [hm,Drive.zero];exact hd)
  simpa only [Drive.gap,←shifted,D,m,comp_apply] using he

theorem below_unit (k:Peak v a) (h:Unit a v x):∀ᶠ t in 𝓝[<] (0:ℝ),D a (x,lane v t)<0:=by
  have he:D a (x,lane v 0)=0:=by rw [begin];exact sub_eq_zero.mpr h.1.fix
  filter_upwards [(eventually_nhdsWithin_sign_eq_of_deriv_pos (response k h) he).filter_mono nhdsWithin_le_nhds,
    eventually_mem_nhdsWithin] with t ht hn
  rw [sub_zero,sign_neg (show t<0 from hn)] at ht;exact sign_eq_neg_one_iff.mp ht

theorem from_left (v:Site):Tendsto (lane v) (𝓝[<] 0) (𝓝 v):=by
  simpa only [begin] using (analytic v 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
def Enter (a:Site→Plane) (v:Site):=∃ᶠ t in 𝓝[<] (0:ℝ),∃ x,Solo a (lane v t) x
theorem Solo.before {a:Site→Plane} (s:Solo a v x) (hy:0<y) (he:0<D a (y,v)):x<y:=by
  rcases lt_trichotomy x y with hh|rfl|hh
  · exact hh
  · exact (he.ne' s.zero).elim
  exact (he.not_gt (s.left hy hh)).elim

theorem controlled (k:Peak v a) (hw:(decode v).α=0) (hs:Shelf a v x):∀ᶠ w in 𝓝 v,Shelf a w x:=by
  obtain ⟨r,hr,he⟩:=Shoal.tiny k hw
  have hh:Jump.window a v r x:=fun y hy=>hs _ ⟨hr.trans_le hy.1,hy.2⟩
  filter_upwards [he,k.window hh] with w hw hh t ht
  exact (le_total t r).elim (fun h=>hw _ ⟨ht.1,h⟩) (fun h=>hh _ ⟨h,ht.2⟩)

theorem no_hit (k:Peak v a) (hw:(decode v).α=0) (hp:Shoal.Push v a) (h:Enter a v):¬Hit a v x:=by
  intro hx
  obtain ⟨z,hz,_,hs⟩:=(show LimitRay a v x from .inr hx).above k
  obtain ⟨y,hy,he⟩:=((show ∀ᶠ t in 𝓝[>] (0:ℝ), t∈Ioo 0 x from Ioo_mem_nhdsGT hx.ray.pos).and hp).exists
  have hu:=from_left v
  have ht:∃ᶠ t in 𝓝[<] (0:ℝ),∀ s∈Ioo y z,0<D a (s,lane v t):=by
    have hb:=(Shoal.ca k (hs y ⟨hy.1,(hy.2.trans hz).le⟩)).eventually_const_lt he
    refine (h.and_eventually (hu.eventually (hb.and (controlled k hw hs)))).mono ?_
    rintro t ⟨⟨r,hr⟩,he,hh⟩ s h'
    exact hr.right ((Solo.before hr hy.1 he).trans h'.1) (fun u hu=>hh _ ⟨hr.hit.ray.pos.trans_le hu.1,hu.2.trans h'.2.le⟩)
  have hm:IsLocalMin (scalar a v) x:=by
    filter_upwards [Ioo_mem_nhds hy.2 hz] with s hs'
    have hc:=Shoal.ca k (hs s ⟨hy.1.trans hs'.1,hs'.2.le⟩)
    rw [show scalar a v x=0 from sub_eq_zero.mpr hx.fix]
    by_contra! hn
    obtain ⟨t,h₁,h₂⟩:=(ht.and_eventually (hu.eventually (hc.eventually_lt_const hn))).exists
    exact h₂.not_gt (h₁ s hs')
  have hd:Unit a v x:=⟨hx,(dr_eq (k.at_hit hx).differentiableAt).trans hm.deriv_eq_zero⟩
  obtain ⟨t,ht,hv⟩:=(ht.and_eventually (below_unit k hd)).exists
  exact hv.not_gt (ht x ⟨hy.2,hz⟩)
end Chambers.Sct.Jump.Shoal.Keel