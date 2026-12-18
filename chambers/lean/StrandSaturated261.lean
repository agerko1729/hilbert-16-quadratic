import PairedReturn261
import SaturatedOrder261

/-! Two small positive returns force both to be
    simple near an order-two weak focus. -/
open Set Function Filter
open scoped Topology
noncomputable section
namespace FourCycles.Confinement.Hopf
variable {F:Field} {a:Plane}
theorem local_pair_simple (P:LyapOrder F a 4) (h:ZeroTrace F a) (he:F.eval a=0):
    ∃ r>0,∀ᶠ d in 𝓝 (Flow.coefficients F,a), (Flow.field d.1).eval d.2=0 →
      ∀ x y:ℝ,x∈Ioo 0 r → y∈Ioo 0 r → x≠y → delta (Flow.field d.1) d.2 x=0 →
      delta (Flow.field d.1) d.2 y=0 → deriv (delta (Flow.field d.1) d.2) x≠0:=by
  classical
  obtain ⟨H⟩:=h.sectionFlow
  obtain ⟨B⟩:=build_half H h
  obtain ⟨u,hu,hu'⟩:=uniform_simple (Signed.gap_analytic H) (P.order h H)
  obtain ⟨s,hs,hs'⟩:=B.descending h
  have hb:|B.partner (origin F a)|<u:=by simpa [Half.partner,origin] using hu
  obtain ⟨t,ht,ht'⟩:=prod_radius (((B.paired h he).and (Signed.physical H)).and
    ((B.partner_smooth h).continuousAt.abs.eventually_lt_const hb))
  let r:=min u (min s t)
  have h₀:r≤u:=min_le_left ..
  have h₁:r≤s:=(min_le_right ..).trans (min_le_left ..)
  have h₂:r≤t:=(min_le_right ..).trans (min_le_right ..)
  refine ⟨r,lt_min hu (lt_min hs ht),?_⟩
  filter_upwards [hu',hs',ht'] with d hu hs ht he x y hx hy hxy ex ey
  let f(z:ℝ):=Signed.gap H (d,z)
  let g(z:ℝ):=B.partner (d,z)
  have hd (z:ℝ) (hz:z∈Ioo 0 r):=ht z ((abs_of_pos hz.1).trans_lt (hz.2.trans_le h₂))
  have eqn (z:ℝ) (hz:z∈Ioo 0 r):delta (Flow.field d.1) d.2 z=z*f z:=(hd z hz).1.2 hz.1 he
  have fx:f x=0:=(mul_eq_zero.mp ((eqn _ hx).symm.trans ex)).resolve_left hx.1.ne'
  have fy:f y=0:=(mul_eq_zero.mp ((eqn _ hy).symm.trans ey)).resolve_left hy.1.ne'
  have hgx:= (hd x hx).1.1 he hx.1
  have hgy:= (hd y hy).1.1 he hy.1
  have hn:g x≠g y:=fun he=>hxy (hs.injOn ⟨hx.1,hx.2.trans_le h₁⟩ ⟨hy.1,hy.2.trans_le h₁⟩ he)
  let T:Finset ℝ:={x,y,g x,g y}
  have hp:g x<0:=hgx.1
  have hq:g y<0:=hgy.1
  have hT:T.card=4:=by
    simp [T,hxy,hn,(hp.trans hx.1).ne',(hp.trans hy.1).ne',(hq.trans hx.1).ne',(hq.trans hy.1).ne']
  have hroot (z:ℝ) (hz:z∈T):|z|<u ∧ f z=0:=by
    simp only [T,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with e|e|e|e <;> rw [e]
    · exact ⟨(abs_of_pos hx.1).trans_lt (hx.2.trans_le h₀),fx⟩
    · exact ⟨(abs_of_pos hy.1).trans_lt (hy.2.trans_le h₀),fy⟩
    · exact ⟨(hd _ hx).2,hgx.2 fx⟩
    exact ⟨(hd _ hy).2,hgy.2 fy⟩
  have hz:deriv f x≠0:=hu T hT hroot _ (by simp [T])
  have hi:delta (Flow.field d.1) d.2 =ᶠ[𝓝 x] (fun t=>t*f t):=by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with z hv using eqn z hv
  rw [hi.deriv_eq,((hasDerivAt_id' x).fun_mul (differentiableAt_of_deriv_ne_zero hz).hasDerivAt).deriv,fx,mul_zero,zero_add]
  exact mul_ne_zero hx.1.ne' hz
end FourCycles.Confinement.Hopf
