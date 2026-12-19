import HingeAligned261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Hinge
open Chambers.Affine
open Offset (Raw)
variable {f g:Coeff} {m z w u v a b:Plane} {M:Matrix2} {p:Raw} {x y r:ℝ}
theorem scale (t:ℝ) (f:Coeff) (z v:Plane):spin f z (t • v)=t^2*spin f z v:=by
  simp [spin,wedge,act];ring
theorem secant (hz:vel f z=0) (hw:vel f w=0):atEdge f z w= -ang f (w-z):=by
  unfold atEdge spin;rw [Sector.secant hz hw];simp [wedge,ang];ring
theorem Aligned.fair (ha:Aligned f z) (hr:Corners.Room f m) (hd:Direct f m)
    (hz:vel f z=0) (hn:z≠m):Fair f m z:=by
  intro w hw hk hh
  rcases lt_trichotomy (atEdge f z w) 0 with h|h|h
  · exact (hh (unique_edge hr.low hz hw hr.zero h
      ((flip hz hr.zero).trans_lt (neg_neg_of_pos (hd _ (sub_ne_zero.mpr hn)))) ha.all)).elim
  · exact ha _ (sub_ne_zero.mpr hk) (neg_eq_zero.mp ((secant hz hw).symm.trans h))
  exact h
theorem Aligned.near (ha:Aligned f z):∀ᶠu in 𝓝 (f,z),Aligned u.1 u.2:=by
  let P:=Coeff×Plane
  let S:Set (P×Plane):={q|ang q.1.1 q.2=0→0<spin q.1.1 q.1.2 q.2}
  have hc:Continuous (fun q:P×Plane=>ang q.1.1 q.2):=by unfold P ang hom;fun_prop
  have he:{(f,z)} ×ˢ Metric.sphere (0:Plane) 1 ⊆ interior S:=by
    rintro ⟨w,v⟩ ⟨rfl,hv⟩
    have hu:v≠0:=by intro hq;simp [hq] at hv
    rw [mem_interior_iff_mem_nhds]
    rcases eq_or_ne (ang f v) 0 with hz|hz
    · filter_upwards [continuous_spin.continuousAt (x:=((f,z),v)) |>.eventually_const_lt (ha _ hu hz)] with y hy
      exact fun _=>hy
    filter_upwards [hc.continuousAt (x:=((f,z),v)) |>.eventually_ne hz] with y hy
    exact fun hh=>(hy hh).elim
  obtain ⟨A,D,hA,_,hB,hD,hh⟩:=generalized_tube_lemma isCompact_singleton
    (isCompact_sphere _ _) isOpen_interior he
  filter_upwards [hA.mem_nhds (hB (mem_singleton _))] with u hu v hv hv'
  let c:=‖v‖⁻¹
  have ht:0<spin u.1 u.2 (c • v):=interior_subset
    (hh (show (u,c • v)∈A×ˢ D from ⟨hu,hD (by simp [norm_smul,c,hv])⟩))
      (by rw [Sector.scale_a,hv',mul_zero])
  rw [scale] at ht
  exact pos_of_mul_pos_right ht (sq_nonneg _)
theorem Aligned.push (ha:Aligned f z) (h:Pushes M u f g) (hd:0<determinant M):Aligned g (act M z+u):=by
  intro v hn hv
  rw [←act_inv M v hd.ne'] at hn hv ⊢
  rw [spin_push h];rw [h.angular] at hv
  exact mul_pos hd (ha _ (fun he=>hn (by rw [he,act_zero])) ((mul_eq_zero.mp hv).resolve_left hd.ne'))

end Chambers.Hinge
