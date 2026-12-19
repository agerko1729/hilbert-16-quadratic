import AscendDuneSafe261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {p : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

namespace Shore
variable (w : Shore) {v t y : ℝ} {z : Plane}

theorem stretch (h : w.Safe v t) {b : ℝ} (hv : v≤b) : w.Safe b t := by
  refine ⟨h.1.trans_le hv,h.2.1,h.2.2.1,?_,fun hz=>(h.2.2.2.2 hz).trans_le (mul_le_mul_of_nonneg_left hv (by linarith only [w.hor]))⟩
  intro y hy
  apply lt_of_lt_of_le (h.2.2.2.1 _ hy)
  unfold test
  gcongr
  exact (zero_lt_one.trans w.big).le

theorem stripe (h : w.Safe v t) : ∃b,v≤b ∧ ∀x∈Icc 0 t,w.Safe b x := by
  let A:= w.N*w.c+w.H-2+t
  let c:= (w.N*w.c+w.H+t+A^2)/(w.N*w.H)
  let d:= (w.M+w.c)^2/(4*w.M)
  obtain ⟨b,hb⟩ := exists_gt (max v (max c d))
  obtain ⟨hv,hc,hd⟩ : v<b ∧ c<b ∧ d<b := by simpa only [max_lt_iff] using hb
  have hg := (div_lt_iff₀ (mul_pos w.pos (zero_lt_one.trans w.big))).mp hc
  have hd' := (div_lt_iff₀ (show 0<4*w.M by linarith only [w.hor])).mp hd
  refine ⟨b,hv.le,fun x hx=>⟨h.1.trans hv,hx.1,by linarith only [hx.2,h.2.2.1],?_,by intro _;linarith only [hd']⟩⟩
  intro y hy
  have hf : 0<w.N*w.test b x y := by
    rw [w.expand hy.ne']
    have he := div_nonneg hx.1 hy.le
    have hk := sub_pos.mpr w.big
    have hpos := mul_nonneg (sub_nonneg.mpr hx.2) he
    unfold A at hg
    linarith only [hg,hpos,hx.2,mul_nonneg hk.le hx.1,mul_pos hk hy,
      sq_nonneg (w.N*w.c+w.H-2+t-2*(x/y)),sq_nonneg (w.N*w.c+w.H-2+t)]
  exact pos_of_mul_pos_right hf w.pos.le

@[fun_prop] theorem siteC : Continuous (fun z:Plane=>(w.site z.1 z.2).emit) := by unfold site;fun_prop
@[fun_prop] theorem markC : Continuous w.mark := by unfold mark;fun_prop
end Shore

def PathBase := {a:Coeff × Plane | a.1∈U ∧ vel a.1 a.2=0}
theorem sizes_still : IsLocallyConstant (fun a:PathBase=>sizes a.1.1 a.1.2) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  rintro ⟨⟨f,m⟩,hf,hm⟩
  have he := (Capture.upper f hf).mark hf hm
  filter_upwards [(continuous_subtype_val.tendsto (⟨(f,m),hf,hm⟩:PathBase)).eventually he]
    with z hz using hz z.2.2

set_option maxHeartbeats 500000 in
theorem carry {a b : Coeff × Plane} (h : JoinedIn PathBase a b) :
    JoinedIn U a.1 b.1 ∧ sizes a.1 a.2=sizes b.1 b.2 := by
  have hj : JoinedIn (Prod.fst '' PathBase) a.1 b.1 := h.map continuous_fst.continuousOn
  refine ⟨hj.mono (by rintro _ ⟨z,hz,rfl⟩;exact hz.1),?_⟩
  let a' : PathBase := ⟨a,h.source_mem⟩
  let b' : PathBase := ⟨b,h.target_mem⟩
  have ha : Joined a' b' := h.joined_subtype
  have he := mk_eq_of_joined ha
  have hj : a'∈connectedComponent b' := ConnectedComponents.coe_eq_coe'.mp he
  have hk := sizes_still.apply_eq_of_isPreconnected (x:=a') (y:=b') isPreconnected_connectedComponent hj mem_connectedComponent
  exact hk

end Chambers.Ascend.Dune
