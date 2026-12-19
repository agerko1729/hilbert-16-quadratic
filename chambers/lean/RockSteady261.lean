import RockGuard261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Rock
open FourCycles Confinement One.Stable Ascend
open Perturb (coefficients)
open Offset (Raw)
open Tests (Ceiling chart spec)
variable {p:Raw} {F:FourCycles.Field} {m:Plane} {x y:ℝ}
open Basin.Turn (DoubleGuard)
variable {f:Coeff}
theorem simple_hit (h:¬neutral f) (hz:(field f).eval m=0) (hx:x∈Ascend.hits (field f) m):
    deriv (Confinement.delta (field f) m) x≠0:=by
  intro he
  rw [delta_eq hx.1 hz,sub_eq_zero] at he
  obtain ⟨G,_,hr⟩:=hx.1.orbit hz (sub_eq_zero.mp hx.2)
  exact h ((Return.neutral_iff_return _).mpr ⟨G,_,_,hr,he⟩)

theorem grip (hg:(0:Plane)∈(field f).good) (hh:(field f).T (1,0)=0)
    (ht:0<(field f).trace 0) (h:¬neutral f) (hc:((field f).nest 0).encard=2):Nonempty (DoubleGuard f):=by
  have he:(hits (field f) 0).encard=2:=(le_antisymm (hit_count hg hh ht.ne') (nest_ray hh 0)).trans hc
  obtain ⟨x,y,hn,hu⟩:=encard_eq_two.mp he
  wlog hl:x<y generalizing x y
  · exact this y x hn.symm (hu.trans (pair_comm ..)) (lt_of_le_of_ne (le_of_not_gt hl) hn.symm)
  have hx:x∈hits (field f) 0:=by rw [hu];simp
  have hy:y∈hits (field f) 0:=by rw [hu];simp
  obtain ⟨Γ,hΓ,hp⟩:=hx.1.orbit hg.1 (sub_eq_zero.mp hx.2)
  have hm:launch 0 x∈Γ∩markRay 0:=hΓ.symm ▸ mem_singleton _
  have hs:=periodic_inside hp.periodic hg hh hm.1
  have hv:=disk_return hp.periodic hs hg.1 hh hx.1.pos hm.1
  obtain ⟨L,hL,ht'⟩:=((show ∀ᶠ r in 𝓝[>] (0:ℝ),r∈Ioo 0 x from Ioo_mem_nhdsGT hx.1.pos).and
    ((source_sign hg ht).filter_mono nhdsWithin_le_nhds)).exists
  have hr (z:ℝ) (hz:z∈Icc L x):HasRay (field f) 0 z:=hv _ ⟨hL.1.trans_le hz.1,hz.2⟩
  obtain ⟨r,hr',h₁,h₂⟩:=find_cross false (f:=Confinement.delta (field f) 0) hL.2
    (fun z hz=>((hr z hz).regular hg.1).1.sub analyticAt_id) ⟨(ht' (hr L ⟨le_rfl,hL.2.le⟩)).le,hx.2.le⟩
  have hrx:r=x:=by
    have ha:r∈hits (field f) 0:=⟨hr r hr',h₁⟩
    rw [hu] at ha
    exact ha.resolve_right (hr'.2.trans_lt hl).ne
  subst r
  have hi:=lt_of_le_of_ne h₂ (simple_hit h hg.1 hx)
  obtain ⟨z,hz,hz'⟩:=changes hg hh ht.ne' hc true
  rw [hu] at hz
  have hz:y=z:=(hz.resolve_left (fun he=>hi.not_ge (he ▸ hz'))).symm
  subst z
  exact ⟨x,y,hl,hx,hy,hi.ne,lt_of_le_of_ne hz' (simple_hit h hg.1 hy).symm,hh,hg,ht.ne'⟩
theorem shield (h:Corners.Room f 0) (hr:Wheel.Rotor f) (ht:DoubleGuard f)
    (hb:∀ᶠ d in 𝓝 (0:ℝ),Ceiling (field (Wheel.bias f d)) 0):¬circuit f:=by
  intro hc
  obtain ⟨N⟩:=network_of_circuit hc
  obtain ⟨u,K,hz,hu,hk,hj⟩:=Wheel.anchored_network (N.interior h.inf (by rw [h.low];norm_num))
    h.simple h.inf h.zero h.det
  rw [Node.Focus,Affine.trace_jac,Affine.determinant_jac] at hu
  have hv:=h.unique hz (by linarith only [hu,sq_nonneg (tr f u)])
  subst u
  apply ht.excludes (hk.guard hr h.det) hj hb
  have hg:=leading_of_good_infinity h.inf
  have hd:Tendsto (Wheel.bias f) (𝓝 0) (𝓝 f):=by simpa only [Wheel.bias_zero] using (Wheel.bias_cont f).tendsto (0:ℝ)
  filter_upwards [hd.eventually (Zeros.leading_persists hg),hd.eventually (Zeros.simple_persists hg h.simple)] with d h₁ h₂
  exact Zeros.finite h₁.1 h₂
end Chambers.Rock