import KeelWall261

/-! Weighted loss of the one-orbit label has
    nonpositive displacement on every smaller ray. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal.Keel
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {a:Site→Plane} {x y z:ℝ} {c:Knot v}
def Inner (a:Site→Plane) (v:Site) (x:ℝ):=Unit a v x ∧ ∀ y,0<y → y<x → D a (y,v)≤0

theorem inner (k:Peak v a) (h:Enter a v) (hx:Unit a v x):Inner a v x:=by
  refine ⟨hx,?_⟩
  intro y hy hh
  by_contra! hn
  have hs:Jump.window a v y x:=fun z hz=>
    disk_return hx.1.periodic hx.1.surrounds hx.1.zero (horiz _) hx.1.ray.pos hx.1.launch_mem _ ⟨hy.trans_le hz.1,hz.2⟩
  have ht:∀ᶠ t in 𝓝[<] (0:ℝ),0<D a (y,lane v t) ∧ Jump.window a (lane v t) y x:=
    (from_left v).eventually (((Shoal.ca k (hs y ⟨le_rfl,hh.le⟩)).eventually_const_lt hn).and (k.window hs))
  obtain ⟨t,⟨r,hr⟩,⟨hy',hz⟩,hx'⟩:=(h.and_eventually (ht.and (below_unit k hx))).exists
  obtain ⟨u,hu,he,_⟩:=One.Stable.find_cross false (f:=Confinement.delta (decode (lane v t)).field (a (lane v t))) hh
    (fun _ hi=>((hz _ hi).regular hr.frame.zero).1.sub analyticAt_id) ⟨hy'.le,hx'.le⟩
  exact ((Solo.before hr hy hy').trans_le hu.1).ne' (hr.only _ ⟨hr.frame.zero,hr.frame.height,hz _ hu,sub_eq_zero.mp he⟩)

theorem Contact.inner (hf:Blocked f) (h:Contact f v) (k:Peak v a):∃ x,Inner a v x:=by
  obtain ⟨x,hx⟩:=h.toLast.contact hf.one h.active k
  exact ⟨x,Keel.inner k ((h.arrive.enter k hf.one).mono fun _ h=>h.2) hx⟩

end Chambers.Sct.Jump.Shoal.Keel